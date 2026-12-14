"""Bounded-concurrency GIR replay; only exact receipt-backed artifacts may be reused."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from .project import ROOT, Project, imports as parse_imports
from .graph import reachable, topological_order, critical_path_weights
import argparse
import json
import sys
import heapq
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from .fixtures import run_fixtures, select_fixtures
from .inspection import render
from .axioms import validate as validate_axioms
from .replay_cache import ReplayCache, Obligations, QualificationTrace, snapshot, digest
from .config import get, replay_jobs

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


def replay_graph(graph, check, jobs, durations=None):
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
            while ready and len(running) < jobs:
                _, name = heapq.heappop(ready)
                running[pool.submit(check, name)] = name
            if not running:
                raise RuntimeError("Replay scheduler stalled")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            # Propagate any failure before releasing another layer of work.
            for future in completed:
                future.result()
            for future in completed:
                sorter.done(running.pop(future))


def expand_local_graph(graph, sources, extra_roots=()):
    """Compatibility helper for synthetic cross-root replay tests."""
    all_edges = {name: sorted(set(graph.get(name, ())) |
                            {dep for dep in parse_imports(path.read_text()) if dep in sources})
                 for name, (path, _, _) in sources.items()}
    selected = reachable(all_edges, [*graph, *extra_roots])
    return {name: all_edges[name] for name in sorted(selected)}


def pinned_search_path(root, raw, packages, sysroot):
    """Only registered package paths and the trusted Lean sysroot are allowed."""
    root = Path(root).resolve()
    project_lib = (root / ".lake/build/lib/lean").resolve()
    allowed = {root / ".lake/packages" / name / ".lake/build/lib/lean":
               "package:" + name for name in packages}
    allowed[Path(sysroot).resolve() / "lib/lean"] = "lean-sysroot"
    paths, order = [], []
    for entry in raw.split(os.pathsep):
        if not entry:
            continue
        path = Path(entry).resolve()
        if path == project_lib:
            continue
        if path not in allowed:
            raise RuntimeError(f"Unregistered Lean search path: {path}")
        if allowed[path] != "lean-sysroot" and any(
                (path / core).is_dir() or (path / (core + ".olean")).exists()
                for core in ("Init", "Lean", "Std", "Lake")):
            raise RuntimeError(f"Package shadows the pinned Lean core: {path}")
        if allowed[path] not in order:
            paths.append(str(path))
            order.append(allowed[path])
    return paths, order


def isolated_env(out, external_path, checked_paths=None):
    """Allow pinned external packages, never any prebuilt local artifacts."""
    if checked_paths is None:
        from .build import observe_dependencies
        sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        checked_paths, _ = pinned_search_path(ROOT, external_path,
                                             observe_dependencies(), sysroot)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *checked_paths])
    return env


def main(*, fresh=False, standalone=False):
    started = time.monotonic()
    phase_start = started
    phase_seconds = {}

    def mark(name):
        nonlocal phase_start
        now = time.monotonic()
        phase_seconds[name] = round(now - phase_start, 6)
        phase_start = now

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=ROOT / ".lake/gir-replay-cache")
    parser.add_argument("--fresh", action="store_true", default=fresh,
                        help="ignore receipts but seed the cache after successful replay")
    parser.add_argument("--log-dir", type=Path,
                        help="directory for standalone package build logs (full only)")
    parser.add_argument("--evidence-from", type=Path, action="append", default=[],
                        help="read-only qualified replay bank; repeat for independent branches")
    parser.add_argument("--history-limit", type=int,
                        default=get("replay", "incremental_history_limit" if not fresh and os.environ.get("GITHUB_ACTIONS") == "true" else "history_limit"),
                        help="maximum historical entries in the writable bank")
    parser.add_argument("--complexity-out", type=Path,
                        help="export resource data from the checked replay environment")
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.history_limit < 0:
        parser.error("--history-limit must be nonnegative")
    if args.log_dir is not None and not standalone:
        parser.error("--log-dir is only for full package qualification")
    if args.fresh and args.evidence_from:
        parser.error("fresh verification cannot use read-only success evidence")
    if args.complexity_out:
        from . import complexity
        revision = complexity.clean_revision()
        if args.complexity_out.exists():
            raise ValueError("complexity output already exists; choose a new path")
    jobs = replay_jobs()
    from .input_manifest import InputManifest
    from .preflight import Preflight
    from .external import Preparation, requested_roots
    from .external_graph import scoped_identities
    from .build import check as check_dependencies, compile_targets, standalone_targets

    manifest = InputManifest.capture(ROOT)
    project = Project(manifest=manifest)
    trace = QualificationTrace()
    planner = ROOT / "scripts/girtools/lean/ReplayPlan.lean"
    obligations = Obligations(directory=args.cache, evidence_from=args.evidence_from,
                              history_limit=args.history_limit, fresh=args.fresh, trace=trace)
    preflight = Preflight(project, obligations, manifest)
    preflight.run()
    modules = project.qualification_modules()
    graph = project.graph(modules)
    order = topological_order(graph)
    mark("preflight")

    # Package acceptance is a distinct obligation, not a second source
    # replay. Full qualification retains it, including the Lake log audit.
    durations = {}
    if standalone:
        with tempfile.TemporaryDirectory(prefix="gir-package-") as tmp:
            logs = (args.log_dir or Path(tmp)).resolve()
            build_log = logs / "gir-build.log"
            compile_targets(standalone_targets(), build_log)
            validate_axioms([build_log])
            durations = build_timings(build_log)
        trace.add(digest(["package-acceptance", manifest.tool_key, manifest.source_key]),
                  kind="obligation", name="package-acceptance")
    mark("package_acceptance")

    preparation = Preparation(ROOT, requested_roots(modules), fresh=args.fresh)
    preparation.run()
    external_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    check_dependencies(receipts=obligations, context=preflight.tools,
                       observations=preparation.observations)
    sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    checked_paths, search_order = pinned_search_path(
        ROOT, external_path, preparation.observations, sysroot)
    external_key = scoped_identities(ROOT, preparation, checked_paths,
                                     Path(sysroot) / "lib/lean", search_order)
    # The preparation and resolved root identities are explicit premises.
    # The external graph has already established each compiled closure.
    prepared = digest(["external-preparation", preparation.data["context"],
                       preparation.data["roots"],
                       {k: v["sha256"] for k, v in preparation.data["artifacts"].items()}])
    trace.add(prepared, [key for name, key in obligations.result_keys.items()
                         if name.startswith("dependency:")],
              reused=preparation.result["mode"] == "reused",
              kind="preparation", name="external-preparation")
    external_nodes = {name: digest(["external-root", name, key])
                      for name, key in external_key.items()}
    for name, key in external_nodes.items():
        trace.add(key, [prepared], kind="external-root", name=name)
    mark("external_preparation")

    keys = snapshot(project, modules, order, external_key, manifest=manifest)
    cache = ReplayCache(args.cache, keys, planner, args.fresh,
                        args.evidence_from, args.history_limit,
                        bank=obligations.bank, trace=trace)
    print(f"Replay plan: {len(cache.missing)} fresh / {len(cache.valid)} reused / {len(order)} total", flush=True)
    mark("plan")
    with tempfile.TemporaryDirectory(prefix="gir-replay-") as tmp:
        out = Path(tmp)
        env = isolated_env(out, external_path, checked_paths)
        import threading
        lock = threading.Lock()

        def check(name):
            if name not in cache.missing:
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
            result = subprocess.run(
                ["lean", f"--root={source_root}", *options, "-o", str(target), str(source)], env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            with lock:
                print(f"Checking {name} ({time.monotonic() - started:.3f}s)", flush=True)
                print(result.stdout, end="", flush=True)
            if result.returncode or BAD.search(result.stdout) or not target.is_file():
                raise RuntimeError(f"Fresh kernel replay failed: {name}")

        print(f"Replaying {len(graph)} modules with {jobs} workers", flush=True)
        print(f"Loaded {len(durations)} Lake timing estimates", flush=True)
        replay_graph(graph, check, jobs, durations)
        for name in order:
            deps = [keys[d] for d in graph[name]]
            deps += [external_nodes[d] for d in modules[name].imports if d in external_nodes]
            trace.add(keys[name], deps, reused=name in cache.valid, kind="module", name=name)
        mark("module_replay")
        # Exact auxiliary evidence extends module evidence, not the kernel.
        obligations.bind_objects(cache, graph, out)

        def fixtures():
            return run_fixtures(env=env, capture=True) or ""

        def axiom_audit():
            audit = out / "AuditAxioms.lean"
            audit.write_text(render("axioms", order, order))
            result = subprocess.run(["lean", str(audit)], env=env, check=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            return result.stdout

        fixture_log = obligations.run("executable-fixtures", [m for m, _ in select_fixtures()], fixtures)
        audit_log = obligations.run("transitive-axioms", order, axiom_audit)
        log = out / "axioms.log"
        log.write_text(fixture_log + "\n" + audit_log)
        validate_axioms([log])
        def blueprint():
            result = subprocess.run([sys.executable, str(ROOT / "blueprint/checks/check_declarations.py"),
                                     "--replay"], env=env, check=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            return result.stdout

        obligations.run("blueprint-links", ["GIR"], blueprint)
        mark("auxiliary_checks")
        profile = None
        if args.complexity_out:
            profile = complexity.replay_prepared(env, revision, cache.keys,
                                                 len(cache.missing), len(cache.valid),
                                                 obligations=obligations)
            profile["evidence"]["verification"]["policy"] = "full" if standalone else ("fresh" if args.fresh else "incremental")
            profile["evidence"]["verification"]["obligations"] = dict(obligations.results)
            profile["evidence"]["verification"]["external_preparation"] = preparation.result
            profile["evidence"]["verification"]["external_environment"] = digest(external_key)
            profile["evidence"]["verification"]["external_root_keys"] = external_key
        mark("complexity_query")
        if args.fresh and (cache.valid or any(value != "fresh" for value in obligations.results.values())):
            raise RuntimeError("fresh verification unexpectedly reused evidence")
        # All cache decisions are checked in one dependency-ordered plan.
        # A fresh run has no reused success evidence, including preparation.
        coverage = trace.certify(planner)
        if args.fresh and coverage["reused"]:
            raise RuntimeError("fresh qualification trace reused evidence")
        if profile is not None:
            profile["evidence"]["verification"]["coverage"] = coverage
            report_inputs = [obligations.result_keys[name] for name in
                             ("prepared-complexity", "machine-complexity")
                             if name in obligations.result_keys]
            profile["evidence"]["verification"]["certificate_graph"] = trace.certificate_graph(
                revision, report_inputs)
        manifest.validate_current()
        # One final external observation and inventory check; publication
        # is still gated by all mandatory checks and the complexity probe.
        preparation.publish()
        cache.publish(out, prune=False)
        obligations.publish()
        mark("validation_and_publication")
        if profile is not None:
            profile["evidence"]["verification"]["wall_seconds"] = dict(phase_seconds)
            profile["evidence"]["verification"]["total_wall_seconds"] = round(time.monotonic() - started, 6)
            args.complexity_out.parent.mkdir(parents=True, exist_ok=True)
            with args.complexity_out.open("x", encoding="utf-8") as stream:
                json.dump(profile, stream, indent=2)
                stream.write("\n")
        if os.getenv("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
                summary.write(f"\n### Actual kernel replay\n\nFresh modules: **{len(cache.missing)}**; reused: **{len(cache.valid)}**; total: **{len(order)}**. All fixtures, axiom audits and blueprint links checked or reused from exact evidence.\n")


if __name__ == "__main__":
    main()
