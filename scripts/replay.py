"""Fresh, bounded-concurrency GIR replay; never import cached GIR artifacts."""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from mathlib_imports import imports as parse_imports
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BAD = re.compile(r"sorryAx|declaration uses .sorry.|PANIC|invalid index")


def replay_graph(graph, check, jobs):
    """Release a module only after every local prerequisite succeeded."""
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    ready = deque()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            ready.extend(sorted(sorter.get_ready()))
            while ready and len(running) < jobs:
                name = ready.popleft()
                running[pool.submit(check, name)] = name
            if not running:
                raise RuntimeError("Replay scheduler stalled")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            # Propagate any failure before releasing another layer of work.
            for future in completed:
                future.result()
            for future in completed:
                sorter.done(running.pop(future))


def project_sources(graph):
    """Map each local module to its actual source root and Lake options."""
    strict_options = ("-DwarningAsError=true",)
    sources = {name: (ROOT / (name.replace(".", "/") + ".lean"), ROOT, strict_options)
               for name in graph}

    def register(path, source_root, options):
        name = ".".join(path.relative_to(source_root).with_suffix("").parts)
        if name in sources:
            raise RuntimeError(f"Duplicate local module: {name}")
        sources[name] = (path, source_root, options)

    vendor = ROOT / "vendor"
    oai_options = ("-DautoImplicit=false",)
    register(vendor / "OAI.lean", vendor, oai_options)
    for path in sorted((vendor / "OAI").rglob("*.lean")):
        register(path, vendor, oai_options)
    for directory, options in (
        (vendor / "anthropic", ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false")),
        (ROOT / "research/contract", strict_options),
    ):
        for path in sorted(directory.rglob("*.lean")):
            register(path, directory, options)
    return sources


def expand_local_graph(graph, sources, extra_roots=()):
    """Replay local compiler/contract dependencies, even across source roots."""
    result = {}
    pending = deque([*graph, *extra_roots])
    while pending:
        name = pending.popleft()
        if name in result:
            continue
        source, _, _ = sources[name]
        deps = set(graph.get(name, ()))
        deps.update(dep for dep in parse_imports(source.read_text()) if dep in sources)
        result[name] = sorted(deps)
        pending.extend(result[name])
    return result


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


def main():
    os.chdir(ROOT)
    jobs = int(os.environ.get("GIR_REPLAY_JOBS", min(2, os.cpu_count() or 1)))
    if jobs < 1:
        raise ValueError("GIR_REPLAY_JOBS must be positive")
    graph = json.loads(subprocess.check_output(
        [sys.executable, "scripts/check_dependencies.py", "--graph"], text=True))
    sources = project_sources(graph)
    roots = [name for name in ("OAI", "AnthropicProbe", "CounterTests") if name in sources]
    graph = expand_local_graph(graph, sources, roots)
    order = list(TopologicalSorter(graph).static_order())
    external_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    with tempfile.TemporaryDirectory(prefix="gir-replay-") as tmp:
        out = Path(tmp)
        env = isolated_env(out, external_path)
        import threading
        lock = threading.Lock()

        def check(name):
            rel = name.replace(".", "/")
            target = out / (rel + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            source, source_root, options = sources[name]
            with lock:
                print(f"Starting {name}", flush=True)
            result = subprocess.run(
                ["lean", f"--root={source_root}", *options, "-o", str(target), str(source)], env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            with lock:
                print(f"Checking {name}", flush=True)
                print(result.stdout, end="", flush=True)
            if result.returncode or BAD.search(result.stdout) or not target.is_file():
                raise RuntimeError(f"Fresh kernel replay failed: {name}")

        print(f"Replaying {len(graph)} modules with {jobs} workers", flush=True)
        replay_graph(graph, check, jobs)
        audit = out / "AuditAxioms.lean"
        audit.write_text("".join(f"import {name}\n" for name in order)
                         + (ROOT / "scripts/CheckAxioms.lean").read_text())
        subprocess.run(["lean", str(audit)], env=env, check=True)


if __name__ == "__main__":
    main()
