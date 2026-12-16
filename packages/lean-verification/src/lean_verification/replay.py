"""Project-independent replay and qualification engine."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from .project import parse_headers
from .graph import reachable, topological_order, critical_path_weights, reverse_graph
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
from .inspection import render
from .axioms import validate as validate_axioms
from .replay_cache import (ReplayCache, Obligations, QualificationTrace, snapshot, digest,
                           artifact_files, file_hash, run_command, finalize_native)

from .resources import (Cost, ResourcePlan, available_memory_mib, bounded_memory,
                        effective_cpu_capacity, initial_worker_memory, memory_budget,
                        lean_command, public_hosted_runner)
from .telemetry import Telemetry, run_source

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


def lake_build_profile(graph, durations, wall_seconds, workers):
    """Observed local compilation work; unreported jobs are unknown, not cache hits."""
    local = {name: durations[name] for name in sorted(graph) if name in durations}
    other = {name: durations[name] for name in sorted(durations) if name not in graph}
    weights = {name: local.get(name, 0.0) for name in graph}
    scores = critical_path_weights(graph, weights)
    consumers = reverse_graph(graph)
    path = []
    if local:
        name = min(graph, key=lambda n: (-scores[n], n))
        while True:
            path.append(name)
            if not consumers[name]:
                break
            name = min(consumers[name], key=lambda n: (-scores[n], n))
    work = sum(local.values())
    span = max(scores.values(), default=0.0)
    return {
        "wall_seconds": round(wall_seconds, 6),
        "cpu_capacity": workers,
        "local_modules": len(graph),
        "timed_local_modules": len(local),
        "untimed_local_modules": sorted(set(graph) - local.keys()),
        "local_module_seconds": local,
        "other_job_seconds": other,
        "observed_local_work_seconds": round(work, 6),
        "observed_local_path_seconds": round(span, 6),
        "observed_local_path": path,
        "observed_work_per_cpu_seconds": round(work / workers, 6),
    }


def write_lake_build_profile(graph, durations, elapsed, cpus, output):
    profile = lake_build_profile(graph, durations, elapsed, cpus)
    output.write_text(json.dumps(profile, indent=2) + "\n", encoding="utf-8")
    print(f"Lake build: {elapsed:.2f}s wall; "
          f"{profile['timed_local_modules']}/{len(graph)} local modules timed; "
          f"{profile['observed_local_path_seconds']:.2f}s observed local critical path",
          flush=True)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write("\n### Standalone Lake compilation\n\n"
                          f"Wall: **{elapsed:.2f}s**. "
                          f"Timed local modules: **{len(durations.keys() & graph.keys())}/{len(graph)}**. "
                          f"Observed local critical path: **{profile['observed_local_path_seconds']:.2f}s**. "
                          "Untimed modules are unknown, not presumed cache hits.\n\n"
                          "| Slowest observed local modules | Seconds |\n| --- | ---: |\n")
            for name, seconds in sorted(profile["local_module_seconds"].items(),
                                        key=lambda item: (-item[1], item[0]))[:10]:
                summary.write(f"| `{name}` | {seconds:.3f} |\n")
    return profile


def compare_workspace_configuration(root, workspace, modules):
    """Compare resolved Lake globs/options with the existing replay catalog."""
    root = Path(root).resolve()
    observed = {}
    for row in workspace["modules"]:
        observed.setdefault(row["name"], []).append(row)

    def relative(value):
        path = Path(value)
        return (root / path).resolve().relative_to(root).as_posix()

    rows = {}
    for name, module in sorted(modules.items()):
        candidates = observed.get(name, [])
        replay_options = sorted(module.options)
        differences = []
        if len(candidates) != 1:
            differences.append("missing-module" if not candidates else "ambiguous-module")
        else:
            row = candidates[0]
            if relative(row["source"]) != relative(module.path):
                differences.append("source")
            if relative(row["source_root"]) != relative(module.source_root):
                differences.append("source-root")
            # Lean may insert implicit core imports; compare non-core names.
            def noncore(names):
                return sorted({n for n in names if n.split(".")[0] not in {"Init", "Lean", "Std", "Lake"}})
            if noncore(row["imports"]) != noncore(module.imports):
                differences.append("imports")
            def flag(key, value):
                # Non-scalar values are outside the supported projection.
                return "-D" + key + "=" + json.dumps(value, ensure_ascii=False)
            lake_options = sorted(flag(key, value) for key, value in row["options"].items())
            if lake_options != replay_options:
                differences.append("options")
            for field in ("lean_args", "weak_lean_args", "plugins", "dynlibs",
                          "precompile_imports", "requires_module_system",
                          "allow_non_modules", "allow_import_all"):
                if row[field]:
                    differences.append(field)
        rows[name] = {"replay_options": replay_options,
                      "lake_candidates": candidates, "differences": differences}
    return {
        "kind": "advisory-workspace-configuration-comparison",
        "libraries": workspace["libraries"],
        "replay_module_count": len(rows),
        "lake_module_count": len(observed),
        "lake_only_modules": sorted(observed.keys() - modules.keys()),
        "different_modules": sorted(n for n, row in rows.items() if row["differences"]),
        "modules": rows,
        "limitations": [
            "Inventory follows root-package library globs and recursively resolved local imports; it is not a record of executed jobs.",
            "Configuration options are not an attestation of actual compiler invocations.",
            "Build-generated setup, CLI overrides, and native import dependencies are not compared.",
            "No acceptance decision depends on this report.",
        ],
    }


def inspect_lake_workspace(root, modules, output):
    from .workspace import load_workspace
    comparison = compare_workspace_configuration(root, load_workspace(root), modules)
    output.write_text(json.dumps(comparison, indent=2) + "\n", encoding="utf-8")
    print(f"Advisory workspace comparison: {len(comparison['different_modules'])}/"
          f"{len(modules)} replay modules differ", flush=True)


def compare_compilation_outputs(lake_out, replay_out, modules, keys):
    """Differential observation, not proof of compiler or package equivalence.

    Byte differences may be caused by serialization or differing build options.
    A matching output also does not attest to the command that created it.
    """
    lake_out, replay_out = Path(lake_out), Path(replay_out)
    rows = {}
    for name in sorted(modules):
        module = modules[name]
        primary = name.replace(".", "/") + ".olean"
        def inventory(root):
            return {p.relative_to(root).as_posix(): file_hash(p)
                    for p in artifact_files(root, name)}
        lake = inventory(lake_out)
        replay = inventory(replay_out)
        if primary not in lake or primary not in replay:
            status = "missing-primary"
        elif lake.keys() != replay.keys():
            status = "different-artifact-set"
        elif lake != replay:
            status = "different-bytes"
        else:
            status = "identical-bytes"
        rows[name] = {
            "replay_key": keys[name],
            "replay_options": list(module.options),
            "replay_imports": list(module.imports),
            "lake": lake, "replay": replay, "status": status,
        }
    expected = {name.replace(".", "/") + ".olean" for name in modules}
    observed = {p.relative_to(lake_out).as_posix()
                for p in lake_out.rglob("*.olean") if p.is_file()}
    statuses = ("missing-primary", "different-artifact-set",
                "different-bytes", "identical-bytes")
    return {
        "kind": "advisory-compilation-comparison",
        "module_count": len(rows),
        "counts": {status: sum(row["status"] == status for row in rows.values())
                   for status in statuses},
        "lake_only_primary_artifacts": sorted(observed - expected),
        "modules": rows,
        "limitations": [
            "Lake artifact presence does not prove a target was built in this run.",
            "Lake compiler arguments are not attested by this comparison.",
            "Matching bytes do not establish package acceptance or replay equivalence.",
            "No acceptance decisions depend on this report.",
        ],
    }


def native_replay(cache, project, graph, out, env, jobs, durations, *, compiler_options=()):
    """One native scheduler owns fresh module execution and artifact restore."""
    rows = []
    for name, deps in graph.items():
        mod = project.modules[name]
        row = dict(key=name, deps=deps, weight=max(1, round(1000 * durations.get(name, 1))))
        if name in cache.missing:
            row.update(mode="fresh", source=str(mod.path), source_root=str(mod.source_root),
                       options=lean_command(*mod.options, *compiler_options, threads=1)[1:], target=str(out / (name.replace(".", "/") + ".olean")))
        else:
            stem = name.rsplit(".", 1)[-1]
            allowed = [stem + ext for ext in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")]
            # Job key is its graph name; the receipt uses a distinct digest.
            row.update(mode="restore", bank=str(cache.origins[name]), receipt_key=cache.keys[name],
                       kind="module", name=name, required=[stem + ".olean"], allowed=allowed,
                       files=cache.receipts[name], destination=str((out / name.replace(".", "/")).parent))
        rows.append(row)
    result = subprocess.run([str(cache.bank.native)],
                            input=json.dumps(dict(operation="replay", workers=jobs, jobs=rows)) + "\n",
                            text=True, env=env, stdout=subprocess.PIPE)
    result.check_returncode()
    completed = json.loads(result.stdout)
    if len(completed) != len(graph) or set(completed) != set(graph):
        raise RuntimeError("native replay returned incomplete coverage")
    known = set()
    for name in completed:
        if not set(graph[name]) <= known:
            raise RuntimeError("native replay returned invalid dependency ordering")
        known.add(name)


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
    headers = parse_headers({name: path.read_text() for name, (path, _, _) in sources.items()})
    all_edges = {name: sorted(set(graph.get(name, ())) |
                            {dep for dep in headers[name] if dep in sources})
                 for name in sources}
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


def isolated_env(out, external_path, checked_paths):
    """Allow pinned external packages, never any prebuilt local artifacts."""
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *checked_paths])
    return env


def main(*, fresh=False, standalone=False, adapter=None, argv=None):
    if adapter is None:
        from .generic_adapter import GenericAdapter
        adapter = GenericAdapter(Path.cwd())
    root = adapter.root
    started = time.monotonic()
    phase_start = started
    phase_seconds = {}

    def mark(name):
        nonlocal phase_start
        now = time.monotonic()
        phase_seconds[name] = round(now - phase_start, 6)
        phase_start = now

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=adapter.cache)
    parser.add_argument("--fresh", action="store_true", default=fresh,
                        help="ignore receipts but seed the cache after successful replay")
    parser.add_argument("--log-dir", type=Path,
                        help="directory for standalone package build logs (full only)")
    parser.add_argument("--qualify-compilation", action="store_true",
                        help="qualify one cold observed Lake compilation, without source replay")
    parser.add_argument("--benchmark-compiled", action="store_true",
                        help="also measure experimental compiled kernel rechecking; never qualification evidence")
    parser.add_argument("--evidence-from", type=Path, action="append", default=[],
                        help="read-only qualified replay bank; repeat for independent branches")
    parser.add_argument("--telemetry-from", type=Path, action="append", default=[],
                        help="read-only telemetry bank; never proof evidence")
    parser.add_argument("--history-limit", type=int, default=None,
                        help="maximum historical entries in the writable bank")
    parser.add_argument("--report", "--complexity-out", dest="complexity_out", type=Path,
                        help="export resource data from the checked replay environment")
    parser.add_argument("--structural-out", type=Path,
                        help="observe structural units during fresh replay compilations (Linux; advisory)")
    parser.add_argument("--replacement-check", nargs=2, type=Path, metavar=("REQUEST", "OUT"),
                        help="observe a source replacement in the qualified replay environment")
    parser.add_argument("--descent-discovery", nargs=2, type=Path, metavar=("REQUEST", "OUT"),
                        help="discover source candidates in the qualified replay environment")
    parser.add_argument("--catalog-out", type=Path,
                        help="observe declarations in the checked object environment (advisory SQLite catalog)")
    args = parser.parse_args(argv)
    descent_request = None
    if args.descent_discovery:
        request, descent_destination = (p.resolve() for p in args.descent_discovery)
        if any(p.is_relative_to(root.resolve()) for p in (request, descent_destination)) or descent_destination.exists():
            parser.error("descent discovery needs an external request and new external output")
        descent_request = json.loads(request.read_text(encoding="utf-8"))
        if (not isinstance(descent_request, dict) or not {"modules", "limit"} <= set(descent_request) <= {"modules", "limit", "helperLimit", "scoreOnly"}
                or type(descent_request.get("scoreOnly", False)) is not bool
                or not isinstance(descent_request["modules"], list)
                or not descent_request["modules"]
                or not all(isinstance(n, str) for n in descent_request["modules"])
                or len(set(descent_request["modules"])) != len(descent_request["modules"])
                or type(descent_request["limit"]) is not int or descent_request["limit"] < 0
                or type(descent_request.get("helperLimit", 0)) is not int
                or descent_request.get("helperLimit", 0) < 0
                or descent_request["limit"] + descent_request.get("helperLimit", 0) == 0):
            parser.error("invalid descent discovery request")

    replacement_request = None
    if args.replacement_check:
        request, replacement_destination = (p.resolve() for p in args.replacement_check)
        if (request == replacement_destination or replacement_destination.exists()
                or any(p.is_relative_to(root.resolve()) for p in (request, replacement_destination))):
            parser.error("replacement observation needs an external request and new external output")
        from .replacement import request_identity
        replacement_request = json.loads(request.read_text(encoding="utf-8"))
        request_identity(replacement_request)

    os.chdir(root)
    if args.catalog_out is not None:
        from .declaration_store import catalog_destination
        args.catalog_out = catalog_destination(root, args.catalog_out)
        other_paths = [p.resolve() for p in (args.complexity_out, args.structural_out) if p is not None]
        if descent_request is not None:
            other_paths.extend((Path(args.descent_discovery[0]).resolve(), descent_destination))
        if replacement_request is not None:
            other_paths.extend((Path(args.replacement_check[0]).resolve(), replacement_destination))
        if args.catalog_out in other_paths:
            parser.error("catalog output must be distinct from other reports")
        if (args.catalog_out.is_relative_to(args.cache.resolve()) or
                any(args.catalog_out.is_relative_to(p.resolve()) for p in args.evidence_from) or
                args.catalog_out.is_relative_to(root / ".lake/packages") or
                args.catalog_out.is_relative_to(root / ".lake/build")):
            parser.error("catalog output must not modify qualification or build artifacts")
    if args.structural_out is not None:
        if args.qualify_compilation:
            parser.error("structural observation of direct Lake compilation is not yet supported")
        if args.structural_out.exists():
            raise ValueError("structural output already exists; choose a new path")
    if args.log_dir is not None and not standalone:
        parser.error("--log-dir is only for full package qualification")
    if args.benchmark_compiled and not (standalone and args.fresh and args.log_dir is not None):
        parser.error("--benchmark-compiled requires full fresh qualification and --log-dir")
    if args.qualify_compilation and not (standalone and args.fresh and args.log_dir is not None):
        parser.error("--qualify-compilation requires full fresh qualification and --log-dir")
    if args.qualify_compilation and args.benchmark_compiled:
        parser.error("choose compilation qualification or the independent replay benchmark")
    if args.fresh and args.evidence_from:
        parser.error("fresh verification cannot use read-only success evidence")
    if args.complexity_out:
        revision = adapter.revision()
        if args.complexity_out.exists():
            raise ValueError("complexity output already exists; choose a new path")
    if args.history_limit is None:
        args.history_limit = getattr(adapter, "history_limit", lambda fresh, standalone: 1024)(args.fresh, standalone)
    if args.history_limit < 0:
        parser.error("--history-limit must be nonnegative")
    cpus = effective_cpu_capacity()
    jobs = (adapter.replay_jobs() if hasattr(adapter, "replay_jobs")
            else int(os.environ.get("LEAN_REPLAY_JOBS", cpus)))
    if public_hosted_runner():
        jobs = min(jobs, cpus)
    if jobs < 1:
        raise ValueError("LEAN_REPLAY_JOBS must be positive")
    from .input_manifest import InputManifest
    from .external import Preparation, requested_roots
    from .external_graph import scoped_identities
    from .build import check as check_dependencies, compile_targets

    manifest = InputManifest.capture(root, policy=getattr(adapter, 'manifest_policy', None))
    project = adapter.project(manifest)
    if args.qualify_compilation:
        # Both adapters now obtain their actual configuration from Lake.
        # The cold build must use the same options as strict qualification.
        if any(set(mod.options) != set(project.actual_options[name])
               for name, mod in project.modules.items()):
            raise ValueError("Lake qualification requires actual build options to match policy")
    trace = QualificationTrace()
    planner = Path(__file__).resolve().parent / "lean/ReplayPlan.lean"
    obligations = Obligations(directory=args.cache, evidence_from=args.evidence_from,
                              history_limit=args.history_limit, fresh=args.fresh, trace=trace)
    adapter.preflight(project, obligations, manifest)
    modules = project.qualification_modules()
    graph = project.graph(modules)
    order = topological_order(graph)
    mark("preflight")

    # Package acceptance and external preparation share a Lake invocation
    # in full qualification. Independent source replay still excludes local
    # Lake artifacts and checks every selected module.
    durations = {}
    cold_build = None
    cold_error = None
    local_build = root / ".lake/build"
    preparation = Preparation(root, requested_roots(modules), fresh=args.fresh)
    if standalone:
        with tempfile.TemporaryDirectory(prefix="lean-package-") as tmp:
            logs = (args.log_dir or Path(tmp)).resolve()
            build_log = logs / getattr(adapter, "build_log_name", "lean-build.log")

            def build_package(external_roots):
                nonlocal durations, cold_build, cold_error
                targets = [*(project.targets if args.qualify_compilation else adapter.targets()),
                           *["+" + name + ":olean" for name in external_roots]]
                build_started = time.monotonic()
                cold = ((args.benchmark_compiled or args.qualify_compilation) and not local_build.is_symlink()
                        and (not local_build.exists() or
                             (local_build.is_dir() and not any(local_build.iterdir()))))
                if args.qualify_compilation and not cold:
                    raise ValueError("compilation qualification requires an empty local Lake build directory")
                if cold:
                    manifest.validate_current()
                if args.qualify_compilation:
                    preparation.validate_current()
                compile_targets(targets, build_log, root=root, no_cache=cold)
                build_elapsed = time.monotonic() - build_started
                adapter.validate_package(build_log)
                durations = build_timings(build_log)
                if args.qualify_compilation:
                    from .compiled import capture_compilation
                    preparation.validate_current()
                    cold_build = capture_compilation(local_build, modules, manifest, build_log, durations)
                if args.benchmark_compiled:
                    if not cold:
                        cold_error = "cold benchmark requires an empty local Lake build directory"
                    else:
                        from .compiled import capture_build
                        try:
                            cold_build = capture_build(local_build / "lib/lean", modules,
                                                       manifest, build_log, durations)
                        except (OSError, ValueError, RuntimeError) as exc:
                            cold_error = str(exc)
                try:
                    write_lake_build_profile(graph, durations, build_elapsed, cpus,
                                             logs / "lake-build-profile.json")
                except (OSError, ValueError) as exc:
                    print(f"Advisory Lake profile unavailable: {exc}", flush=True)
                trace.add(digest(["package-acceptance", manifest.tool_key, manifest.source_key]),
                          kind="obligation", name="package-acceptance")
                mark("package_acceptance")

            if args.qualify_compilation:
                # Prepare and observe external objects before any local compilation;
                # the local build may not change this environment.
                preparation.run()
                raw_before = subprocess.check_output(
                    ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
                sysroot_before = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
                search_before = pinned_search_path(root, raw_before, preparation.observations,
                                                  sysroot_before)
                build_package([])
            elif args.fresh:
                preparation.run(build_all=build_package)
            else:
                build_package([])
                preparation.run()
    else:
        mark("package_acceptance")
        preparation.run()
    external_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    check_dependencies(root=root, receipts=obligations, context=manifest.tool_key,
                       observations=preparation.observations)
    sysroot = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    checked_paths, search_order = pinned_search_path(
        root, external_path, preparation.observations, sysroot)
    if args.qualify_compilation and (sysroot != sysroot_before or
                                    (checked_paths, search_order) != search_before):
        raise RuntimeError("compiler search environment changed during compilation")
    external_key = scoped_identities(root, preparation, checked_paths,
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
    if args.benchmark_compiled:
        from .compiled import recheck
        def validate_benchmark_inputs():
            manifest.validate_current()
            preparation.validate_current()
        destination = args.log_dir.resolve() / "compiled-kernel-benchmark.json"
        try:
            if cold_build is None:
                raise ValueError(cold_error or "missing cold build transaction")
            benchmark = recheck(root, local_build / "lib/lean", modules,
                                checked_paths, sysroot, validate_inputs=validate_benchmark_inputs,
                                build_provenance=cold_build, manifest=manifest)
        except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
            benchmark = {"kind": "advisory-compiled-kernel-recheck",
                         "acceptance_evidence": False, "error": str(exc)}
        destination.write_text(json.dumps(benchmark, indent=2) + "\n", encoding="utf-8")
        print("Experimental compiled recheck: " +
              ("incomplete: " + benchmark["error"] if "error" in benchmark else
               f"{benchmark['kernel_check_wall_seconds']:.3f}s kernel; "
               f"{benchmark['total_wall_seconds']:.3f}s total"), flush=True)
        mark("compiled_kernel_benchmark")

    compilation_key = None
    if args.qualify_compilation:
        from .compiled import inventory
        if inventory(local_build / "lib/lean", modules) != cold_build["artifacts"]:
            raise RuntimeError("compiled objects changed after capture")
        # Bind the observed compilation to exact external dependencies and
        # object digests. This is not an independent replay certificate.
        compilation_key = digest(["lake-compilation", cold_build, external_key,
                                  list(project.targets), search_order])
        obligations.run_key("lake-compilation", compilation_key,
                            lambda: json.dumps(cold_build, sort_keys=True),
                            deps=[prepared, *external_nodes.values()])
    keys = snapshot(project, modules, order, external_key, manifest=manifest,
                    method="lake-compilation" if args.qualify_compilation else "source-replay")
    cache = ReplayCache(args.cache, keys, planner, args.fresh,
                        args.evidence_from, args.history_limit,
                        bank=obligations.bank, trace=trace)
    print(f"Replay plan: {len(cache.missing)} fresh / {len(cache.valid)} reused / {len(order)} total", flush=True)
    mark("plan")
    telemetry = Telemetry.collect(args.cache, [*args.evidence_from, *args.telemetry_from],
                                  seed=getattr(adapter, "telemetry_seed", None))
    environment = digest({"lean": manifest.environment["lean"], "platform": platform.system(),
                          "architecture": platform.machine(), "cpu_capacity": cpus,
                          "hosted": public_hosted_runner(), "threads": 1})
    costs = telemetry.estimates(keys, environment)
    available = bounded_memory(available_memory_mib())
    reserve = getattr(adapter, "memory_reserve_mib", lambda: 2048)()
    budget = memory_budget(available, reserve)
    if available is None:
        jobs = 1
    plan = ResourcePlan(budget, initial_worker_memory(budget, jobs), costs, cache.valid)
    durations.update({name: cost.seconds for name, cost in costs.items()})
    durations.update(dict.fromkeys(cache.valid, 0.001))
    with tempfile.TemporaryDirectory(prefix="lean-replay-") as tmp:
        out = Path(tmp)
        env = isolated_env(out, external_path, checked_paths)
        from . import structural
        env.pop(structural.ENV, None)
        compiler_options, reports = (), None
        compile_env = env
        if args.structural_out is not None and cache.missing:
            compiler_options, reports = structural.prepare(out / "structural", sysroot, env)
            compile_env = dict(env, **{structural.ENV: str(reports)})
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
            command = lean_command(f"--root={source_root}", *options, *compiler_options, "-o", str(target), str(source), threads=1)
            rss = None
            # GNU time records per-child peak RSS independently of other workers.
            # If unavailable, use the conservative memory estimate.
            if sys.platform.startswith("linux") and Path("/usr/bin/time").is_file():
                with tempfile.TemporaryDirectory(prefix="gir-rss-") as timing:
                    report = Path(timing) / "rss"
                    result = subprocess.run(["/usr/bin/time", "-f", "%M", "-o", str(report),
                                             *command], env=compile_env, stdout=subprocess.PIPE,
                                            stderr=subprocess.STDOUT, text=True)
                    try:
                        rss = max(1, (int(report.read_text().strip()) + 1023) // 1024)
                    except (ValueError, OSError):
                        pass
            else:
                result = subprocess.run(command, env=compile_env, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, text=True)
            elapsed = max(0.001, time.monotonic() - started)
            with lock:
                print(f"Checking {name} ({elapsed:.3f}s, peak RSS {rss if rss is not None else 'unknown'} MiB)", flush=True)
                print(result.stdout, end="", flush=True)
            if result.returncode or BAD.search(result.stdout) or not target.is_file():
                raise RuntimeError(f"Fresh kernel replay failed: {name}")
            return Cost(elapsed, rss)

        if not args.qualify_compilation:
            print(f"Replaying {len(graph)} modules: worker ceiling {jobs}, CPU capacity {cpus}, one Lean task thread per worker, "
                  f"estimated memory budget {budget} MiB (available {available}), "
                  f"{len(costs)} historical costs", flush=True)
            print(f"Loaded {len(durations)} scheduling estimates", flush=True)
        if args.qualify_compilation:
            import shutil
            from .compiled import inventory
            # Copy only the captured local Lean objects into the isolated
            # audit environment. Never consult the mutable Lake output later.
            for relative in cold_build["artifacts"]:
                destination = out / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(local_build / "lib/lean" / relative, destination)
            if inventory(out, modules) != cold_build["artifacts"]:
                raise RuntimeError("compiled objects changed while isolating audit inputs")
            print(f"Qualified compilation: {len(order)} modules; no source replay", flush=True)
        elif cache.bank.native is not None:
            # Conservative worker admission; native per-child RSS is not yet observed.
            peak = max((plan.estimate(name) for name in cache.missing), default=1)
            native_jobs = min(jobs, max(1, budget // peak))
            print(f"Native replay: {native_jobs} workers; per-module RSS unavailable", flush=True)
            native_replay(cache, project, graph, out, compile_env, native_jobs, durations,
                          compiler_options=compiler_options)
        else:
            replay_graph(graph, check, jobs, durations, resources=plan)
        structural_report = (structural.collect(reports, order, cache.missing, keys, graph,
                                                digest(external_key))
                             if args.structural_out is not None else None)
        for name in order:
            deps = [keys[d] for d in graph[name]]
            deps += [external_nodes[d] for d in modules[name].imports if d in external_nodes]
            if compilation_key is not None:
                deps.append(compilation_key)
            trace.add(keys[name], deps, reused=name in cache.valid, kind="module", name=name)
        mark("module_replay")
        if standalone and args.log_dir is not None and not args.qualify_compilation:
            try:
                comparison = compare_compilation_outputs(
                    root / ".lake/build/lib/lean", out, modules, keys)
                path = args.log_dir.resolve() / "lake-replay-comparison.json"
                path.write_text(json.dumps(comparison, indent=2) + "\n", encoding="utf-8")
                print("Advisory Lake/replay comparison: " +
                      json.dumps(comparison["counts"], sort_keys=True), flush=True)
            except (OSError, ValueError) as exc:
                print(f"Advisory Lake/replay comparison unavailable: {exc}", flush=True)
        if standalone and args.log_dir is not None and not args.qualify_compilation:
            try:
                inspect_lake_workspace(root, modules,
                                       args.log_dir.resolve() / "lake-workspace-comparison.json")
            except subprocess.CalledProcessError as exc:
                print(f"Advisory Lake workspace inspection failed: {exc.stdout}", flush=True)
            except (OSError, ValueError, KeyError, TypeError) as exc:
                print(f"Advisory Lake workspace inspection unavailable: {exc}", flush=True)
        mark("compilation_comparison")
        # Exact auxiliary evidence extends module evidence, not the kernel.
        obligations.bind_objects(cache, graph, out)

        def axiom_audit():
            audit = out / "AuditAxioms.lean"
            audit.write_text(render("axioms", order, order))
            output = run_command(lean_command(str(audit)), cwd=root, env=env)
            print(output, end="", flush=True)
            return output

        fixture_log = adapter.before_audit(obligations, env)
        audit_log = obligations.run("transitive-axioms", order, axiom_audit)
        log = out / "axioms.log"
        log.write_text(fixture_log + "\n" + audit_log)
        validate_axioms([log])
        adapter.after_audit(obligations, env)
        replacement_observation = None
        if replacement_request is not None:
            from .replacement import observe
            replacement_observation = observe(
                root, env, out, modules, graph, keys, manifest, external_key, cache,
                replacement_request, replacement_destination)
        descent_report = None
        if descent_request is not None:
            from .inspection import discover
            from .descent import combined_previews
            scope = descent_request["modules"]
            if not set(scope) <= modules.keys():
                raise ValueError("descent discovery scope outside qualification")
            report = discover(root, scope, propose=True, env=env)
            descent_report = combined_previews(
                root, project, report, descent_request["limit"],
                helper_limit=descent_request.get("helperLimit", 0), search_path=env["LEAN_PATH"],
                score_only=descent_request.get("scoreOnly", False))
            descent_report["modules"] = sorted(scope)
            descent_report["sourceKey"] = manifest.source_key
        mark("auxiliary_checks")
        profile = None
        if args.complexity_out:
            prior_report_checks = set(obligations.result_keys)
            profile = adapter.report(env, revision, cache, obligations)
            report_inputs = [key for name, key in obligations.result_keys.items()
                             if name not in prior_report_checks] or list(cache.keys.values())
            profile["evidence"]["verification"]["policy"] = "full" if standalone else ("fresh" if args.fresh else "incremental")
            if args.qualify_compilation:
                profile["evidence"]["verification"]["compilation_method"] = "cold-lake-compilation"
                profile["evidence"]["verification"]["compilation_transaction"] = cold_build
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
            profile["evidence"]["verification"]["certificate_graph"] = trace.certificate_graph(
                revision, report_inputs)
        catalog = None
        if args.catalog_out is not None:
            from .catalog_binding import observe_replay_catalog
            catalog = observe_replay_catalog(root, out, modules, env, obligations=obligations,
                                             trace=trace, preparation=preparation, prepared=prepared,
                                             external_key=external_key, external_nodes=external_nodes,
                                             compilation_key=compilation_key,
                                             reuse_at=None if args.fresh else args.catalog_out,
                                             source_key=manifest.source_key, tool_key=manifest.tool_key)
            mark("declaration_catalog")
        manifest.validate_current()
        if args.qualify_compilation:
            from .compiled import inventory
            if inventory(out, modules) != cold_build["artifacts"]:
                raise RuntimeError("qualified objects changed during auxiliary checks")
            preparation.validate_current()
        # One final external observation and inventory check; publication
        # is still gated by all mandatory checks and the complexity probe.
        if cache.bank.native is not None:
            preparation.validate_current()
            if finalize_native(trace, cache, obligations, preparation, out, args.fresh) != coverage:
                raise RuntimeError("native publication coverage mismatch")
        else:
            preparation.publish()
            cache.publish(out, prune=False)
            obligations.publish()
        try:
            if args.structural_out is None:
                telemetry.record(plan.measurements, cache.keys, environment, run_source())
            telemetry.publish(args.cache)
            print(f"Advisory telemetry: {len(telemetry.rows)} observations", flush=True)
        except (OSError, ValueError, sqlite3.Error) as exc:
            print(f"Advisory telemetry unavailable: {exc}", flush=True)
        mark("validation_and_publication")
        if catalog is not None:
            catalog_key = catalog.publish(args.catalog_out, modules, source_key=manifest.source_key,
                                          tool_key=manifest.tool_key)
            print(f"Declaration catalog snapshot: {catalog_key}", flush=True)
            print("Declaration catalog metrics: " + json.dumps(catalog.metrics, sort_keys=True), flush=True)
        if profile is not None:
            profile["evidence"]["verification"]["wall_seconds"] = dict(phase_seconds)
            profile["evidence"]["verification"]["total_wall_seconds"] = round(time.monotonic() - started, 6)
            args.complexity_out.parent.mkdir(parents=True, exist_ok=True)
            with args.complexity_out.open("x", encoding="utf-8") as stream:
                json.dump(profile, stream, indent=2)
                stream.write("\n")
        if structural_report is not None:
            args.structural_out.parent.mkdir(parents=True, exist_ok=True)
            with args.structural_out.open("x", encoding="utf-8") as stream:
                json.dump(structural_report, stream, indent=2)
                stream.write("\n")
        if descent_report is not None:
            with descent_destination.open("x", encoding="utf-8") as stream:
                json.dump(descent_report, stream, indent=2)
                stream.write("\n")
        if replacement_observation is not None:
            with replacement_destination.open("x", encoding="utf-8") as stream:
                json.dump(replacement_observation, stream, indent=2)
                stream.write("\n")
        if os.getenv("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
                event = "Observed Lake compilation" if args.qualify_compilation else "Actual kernel replay"
                summary.write(f"\n### {event}\n\nFresh modules: **{len(cache.missing)}**; reused: **{len(cache.valid)}**; total: **{len(order)}**. All configured checks and axiom audits checked or reused from exact evidence.\n")


if __name__ == "__main__":
    main()
