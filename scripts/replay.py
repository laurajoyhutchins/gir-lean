"""Fresh, bounded-concurrency GIR replay; never import cached GIR artifacts."""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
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


def isolated_env(out, external_path):
    """Keep pinned external packages and OAI; exclude the root build library."""
    project_lib = (ROOT / ".lake/build/lib/lean").resolve()
    external = []
    for entry in external_path.split(os.pathsep):
        if not entry:
            continue
        path = Path(entry).resolve()
        if path == project_lib:
            continue
        # Fail closed on any additional search path from the root build.
        if path.is_relative_to((ROOT / ".lake/build").resolve()):
            raise RuntimeError(f"Unexpected project build search path: {path}")
        external.append(str(path))
    # Preserve the existing trust boundary: OAI is source-pinned and
    # Lake-built; GIR and GIRTests are independently replayed from source.
    vendor_path = out / "vendor"
    vendor_path.mkdir()
    for artifact in project_lib.glob("OAI*"):
        if artifact.name == "OAI" or artifact.name.startswith("OAI."):
            (vendor_path / artifact.name).symlink_to(artifact)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(vendor_path), *external])
    return env


def main():
    os.chdir(ROOT)
    jobs = int(os.environ.get("GIR_REPLAY_JOBS", min(2, os.cpu_count() or 1)))
    if jobs < 1:
        raise ValueError("GIR_REPLAY_JOBS must be positive")
    graph = json.loads(subprocess.check_output(
        [sys.executable, "scripts/check_dependencies.py", "--graph"], text=True))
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
            result = subprocess.run(
                ["lean", "-o", str(target), rel + ".lean"], env=env,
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
