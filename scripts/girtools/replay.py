"""Bounded-concurrency GIR replay; only exact receipt-backed artifacts may be reused."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from .project import ROOT, Project, imports as parse_imports
from .boundaries import validate
from .graph import reachable, topological_order, critical_path_weights
import argparse
import json
import sys
import heapq
import os
import platform
import sqlite3
from pathlib import Path
import re
import subprocess
import tempfile
import time
from .fixtures import run_fixtures
from .inspection import render
from .axioms import validate as validate_axioms
from .replay_cache import ReplayCache, snapshot
from .config import get, replay_jobs
from .resources import (Cost, ResourcePlan, available_memory_mib,
                        bounded_memory, effective_cpu_capacity, initial_worker_memory, memory_budget,
                        lean_command, lake_command, public_hosted_runner)
from .telemetry import Telemetry, run_source
from .metadata import fingerprint

BAD = re.compile(r"sorryAx|declaration uses .sorry.|PANIC|invalid index")


def build_timings(path):
    """Read Lake's recorded build durations; missing/replayed modules use unit cost."""
    if not path:
        return {}
    pattern = re.compile(r"Built ([^\s]+) \((?:(\d+)m\s*)?(\d+(?:\.\d+)?)(ms|s)\)")
    result = {}
    for name, minutes, value, unit in pattern.findall(Path(path).read_text()):
        result[name] = max(0.001, 60 * int(minutes or 0) + float(value) / (1000 if unit == "ms" else 1))
    return result


def replay_graph(graph, check, jobs, durations=None, *, resources=None):
    """Prioritize the critical path without relaxing dependency or failure ordering."""
    if jobs < 1:
        raise ValueError("Replay worker count must be positive")
    priority = critical_path_weights(graph, durations)
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    ready = []
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for name in sorter.get_ready():
                heapq.heappush(ready, (-priority[name], name))
            # Fill available slots by critical-path priority, subject to the
            # estimated memory budget. Scan past a blocked task to find a fit.
            deferred = []
            reserved = sum(memory for _, memory in running.values())
            while ready and len(running) < jobs:
                item = heapq.heappop(ready)
                _, name = item
                memory = resources.estimate(name) if resources is not None else 0
                if resources is not None and running and reserved + memory > resources.budget:
                    deferred.append(item)
                    continue
                # A single oversized module must still be attempted, never skipped.
                running[pool.submit(check, name)] = (name, memory)
                reserved += memory
            for item in deferred:
                heapq.heappush(ready, item)
            if not running:
                raise RuntimeError("Replay scheduler stalled")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            # Propagate any failure before releasing another layer of work.
            results = {future: future.result() for future in completed}
            for future, result in results.items():
                name, _ = running.pop(future)
                if resources is not None:
                    resources.record(name, result)
                sorter.done(name)


def expand_local_graph(graph, sources, extra_roots=()):
    """Compatibility helper for synthetic cross-root replay tests."""
    all_edges = {name: sorted(set(graph.get(name, ())) |
                            {dep for dep in parse_imports(path.read_text()) if dep in sources})
                 for name, (path, _, _) in sources.items()}
    selected = reachable(all_edges, [*graph, *extra_roots])
    return {name: all_edges[name] for name in sorted(selected)}


def isolated_env(out, external_path):
    """Allow pinned external packages, never any prebuilt local artifacts."""
    project_lib = (ROOT / ".lake/build/lib/lean").resolve()
    external = []
    for entry in external_path.split(os.pathsep):
        if not entry:
            continue
        path = Path(entry).resolve()
        if path == project_lib:
            continue
        if path.is_relative_to((ROOT / ".lake/build").resolve()):
            raise RuntimeError(f"Unexpected project build search path: {path}")
        external.append(str(path))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *external])
    return env


def main(default_cache=None, *, incremental=False):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=default_cache)
    parser.add_argument("--fresh", action="store_true", help="ignore receipts but seed the cache after successful replay")
    parser.add_argument("--evidence-from", type=Path, action="append", default=[],
                        help="read-only qualified replay bank; repeat for independent branches")
    parser.add_argument("--telemetry-from", type=Path, action="append", default=[],
                        help="read-only measurement database; never a proof evidence bank")
    parser.add_argument("--history-limit", type=int, default=get("replay", "incremental_history_limit" if incremental else "history_limit"),
                        help="maximum historical entries in the writable bank")
    parser.add_argument("--complexity-out", type=Path,
                        help="export resource data from the checked replay environment")
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.history_limit < 0:
        parser.error("--history-limit must be nonnegative")
    if args.evidence_from and not args.cache:
        parser.error("--evidence-from requires --cache")
    if args.complexity_out and not args.cache:
        parser.error("--complexity-out requires receipt-backed replay")
    if args.complexity_out:
        from . import complexity
        revision = complexity.clean_revision()
        if args.complexity_out.exists():
            raise ValueError("complexity output already exists; choose a new path")
    lean_version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(lean_version, flush=True)
    cpus = effective_cpu_capacity()
    jobs = replay_jobs(cpu_count=cpus)
    project = Project()
    validate(project)
    modules = project.qualification_modules()
    graph = project.graph(modules)
    order = topological_order(graph)
    if args.cache and not args.fresh:
        # Build only external prerequisites, never a second local GIR compilation.
        external = sorted({dep for mod in modules.values() for dep in mod.imports
                           if dep not in modules and dep.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}})
        if external:
            subprocess.run(lake_command("--rehash", "build", *["+" + d + ":olean" for d in external]), check=True)
        from .build import check as check_dependencies
        check_dependencies()
    cache = None
    if args.cache:
        cache = ReplayCache(args.cache, snapshot(project, modules, order),
                            ROOT / "scripts/girtools/lean/ReplayPlan.lean", args.fresh,
                            args.evidence_from, args.history_limit)
        print(f"Replay plan: {len(cache.missing)} fresh / {len(cache.valid)} reused / {len(order)} total", flush=True)
    keys = cache.keys if cache else dict.fromkeys(graph)
    environment = fingerprint({"lean": lean_version, "platform": platform.system(),
                               "architecture": platform.machine(), "cpu_capacity": cpus,
                               "hosted": public_hosted_runner(), "threads": 1})
    telemetry = Telemetry.collect(args.cache, [*args.evidence_from, *args.telemetry_from])
    costs = telemetry.estimates(keys, environment)
    available = bounded_memory(available_memory_mib())
    reserve = get("replay", "memory_reserve_mib")
    budget = memory_budget(available, reserve)
    if available is None:
        jobs = 1  # do not assume the advertised memory is currently available
    initial = initial_worker_memory(budget, jobs)
    plan = ResourcePlan(budget, initial, costs, cache.valid if cache else ())
    durations = build_timings(os.environ.get("GIR_BUILD_LOG"))
    durations.update({name: cost.seconds for name, cost in costs.items()})
    if cache:
        durations.update(dict.fromkeys(cache.valid, 0.001))
    external_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    with tempfile.TemporaryDirectory(prefix="gir-replay-") as tmp:
        out = Path(tmp)
        env = isolated_env(out, external_path)
        import threading
        lock = threading.Lock()

        def check(name):
            if cache is not None and name not in cache.missing:
                cache.restore(name, out)
                with lock:
                    print(f"Reusing {name}", flush=True)
                return
            rel = name.replace(".", "/")
            target = out / (rel + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            mod = project.modules[name]
            source, source_root, options = mod.path, mod.source_root, mod.options
            with lock:
                print(f"Starting {name}", flush=True)
            started = time.monotonic()
            command = lean_command(f"--root={source_root}", *options, "-o", str(target), str(source), threads=1)
            rss = None
            # GNU time records per-child peak RSS independently of other workers.
            # If unavailable, use the conservative memory estimate.
            if sys.platform.startswith("linux") and Path("/usr/bin/time").is_file():
                with tempfile.TemporaryDirectory(prefix="gir-rss-") as timing:
                    report = Path(timing) / "rss"
                    result = subprocess.run(["/usr/bin/time", "-f", "%M", "-o", str(report),
                                             *command], env=env, stdout=subprocess.PIPE,
                                            stderr=subprocess.STDOUT, text=True)
                    try:
                        rss = max(1, (int(report.read_text().strip()) + 1023) // 1024)
                    except (ValueError, OSError):
                        pass
            else:
                result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, text=True)
            elapsed = max(0.001, time.monotonic() - started)
            with lock:
                print(f"Checking {name} ({elapsed:.3f}s, peak RSS {rss if rss is not None else 'unknown'} MiB)", flush=True)
                print(result.stdout, end="", flush=True)
            if result.returncode or BAD.search(result.stdout) or not target.is_file():
                raise RuntimeError(f"Fresh kernel replay failed: {name}")
            return Cost(elapsed, rss)

        print(f"Replaying {len(graph)} modules: worker ceiling {jobs}, CPU capacity {cpus}, one Lean task thread per worker, "
              f"estimated memory budget {budget} MiB (available {available}), "
              f"{len(costs)} historical costs", flush=True)
        print(f"Loaded {len(durations)} scheduling estimates", flush=True)
        replay_graph(graph, check, jobs, durations, resources=plan)
        # Run every executable fixture against the complete qualified environment.
        fixture_log = run_fixtures(env=env, capture=True)
        audit = out / "AuditAxioms.lean"
        audit.write_text(render("axioms", order, order))
        result = subprocess.run(lean_command(str(audit)), env=env, check=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        log = out / "axioms.log"
        log.write_text((fixture_log or "") + "\n" + result.stdout)
        validate_axioms([log])
        if cache is not None:
            subprocess.run([sys.executable, str(ROOT / "blueprint/checks/check_declarations.py"), "--replay"], env=env, check=True)
            if snapshot(project, modules, order) != cache.keys:
                raise RuntimeError("replay inputs changed during checking")
            cache.publish(out)
            try:
                telemetry.record(plan.measurements, cache.keys, environment, run_source())
                telemetry.publish(args.cache)
                print(f"Advisory telemetry: {len(telemetry.rows)} observations, "
                      f"{len(telemetry.imports)} migrated sources", flush=True)
            except (OSError, ValueError, sqlite3.Error) as exc:
                print(f"Advisory cost database unavailable: {exc}", flush=True)
            if args.complexity_out:
                profile = complexity.replay_prepared(env, revision, cache.keys,
                                                     len(cache.missing), len(cache.valid))
                if snapshot(project, modules, order) != cache.keys:
                    raise RuntimeError("replay inputs changed during complexity query")
                args.complexity_out.parent.mkdir(parents=True, exist_ok=True)
                with args.complexity_out.open("x", encoding="utf-8") as stream:
                    json.dump(profile, stream, indent=2)
                    stream.write("\n")
            if os.getenv("GITHUB_STEP_SUMMARY"):
                with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
                    summary.write(f"\n### Actual kernel replay\n\nFresh modules: **{len(cache.missing)}**; reused: **{len(cache.valid)}**; total: **{len(order)}**. All fixtures, axiom audits and blueprint links checked.\n")


if __name__ == "__main__":
    main()
