"""Run the shared importable Lean workspace library with the pinned toolchain.

A private process-local object directory serves the interpreted CLI bridge.
No installed or project-local olean is trusted as the helper implementation.
"""
from contextlib import contextmanager
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


@lru_cache(maxsize=8)
def _workspace_objects(prefix, source_digest):
    directory = TemporaryDirectory(prefix="lean-verification-helper-")
    source = Path(__file__).resolve().parent / "lean/LakeWorkspace.lean"
    if hashlib.sha256(source.read_bytes()).hexdigest() != source_digest:
        raise RuntimeError("workspace helper changed before compilation")
    env = dict(os.environ, LEAN_PATH=directory.name)
    env.pop("LEAN_SRC_PATH", None)
    subprocess.run([str(prefix / "bin/lean"), "-DwarningAsError=true",
                    "--root=" + str(source.parent), "-o",
                    str(Path(directory.name) / "LakeWorkspace.olean"), str(source)],
                   env=env, check=True)
    if hashlib.sha256(source.read_bytes()).hexdigest() != source_digest:
        raise RuntimeError("workspace helper changed during compilation")
    return directory


@contextmanager
def helper_command(source, *args, root=None):
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"],
                                         cwd=root, text=True).strip()).resolve()
    library = Path(__file__).resolve().parent / "lean/LakeWorkspace.lean"
    objects = _workspace_objects(prefix, hashlib.sha256(library.read_bytes()).hexdigest())
    env = dict(os.environ, LEAN_PATH=objects.name)
    env.pop("LEAN_SRC_PATH", None)
    shared = [prefix / "lib/lean" / name for name in ("libLake_shared.so", "libLake_shared.dylib")]
    shared.append(prefix / "bin/libLake_shared.dll")
    available = [p for p in shared if p.is_file()]
    if len(available) != 1:
        raise RuntimeError("expected one pinned Lake shared library")
    yield ([str(prefix / "bin/lean"), "--load-dynlib=" + str(available[0]),
            "-DwarningAsError=true", "--run", str(source), *args], env)
