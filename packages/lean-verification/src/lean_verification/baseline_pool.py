"""Round-local baseline compilation reuse; never qualification evidence."""
import hashlib
import os
from pathlib import Path
import shutil

from .replay_cache import artifact_files, file_hash


class BaselinePool:
    """Private immutable originals, copied into each isolated preview root.

    The caller owns one fixed checkout and imported artifact environment for
    this scoring/compilation round. No entries survive into another replay
    epoch. For bundles, include the exact artifact identities of the entire
    preceding baseline overlay (conservative even for independent modules).
    """
    def __init__(self, directory, root, search_path):
        self.directory = Path(directory)
        self.root = Path(root).resolve()
        self.env = dict(os.environ, LEAN_PATH=search_path)
        self.entries = {}
        self.compiled = 0
        self.reused = 0

    @staticmethod
    def _objects(root, name):
        files = {p.relative_to(root).as_posix(): file_hash(p)
                 for p in artifact_files(root, name)}
        if name.replace(".", "/") + ".olean" not in files:
            raise ValueError("missing compiled baseline object: " + name)
        return files

    def materialize(self, compile_variant, root, env, destination, module, source, *, preceding=()):
        root, destination = Path(root).resolve(), Path(destination)
        if root != self.root or env != self.env:
            raise ValueError("baseline compilation environment changed")
        if module.name in preceding or len(set(preceding)) != len(preceding):
            raise ValueError("invalid baseline overlay")
        # A destination contains only this preview's baseline artifacts.
        # Never use an edited candidate as an input to the shared pool.
        overlay = tuple((name, tuple(sorted(self._objects(destination, name).items())))
                        for name in preceding)
        key = (module.name, str(module.path), tuple(module.options),
               hashlib.sha256(source).hexdigest(), overlay)
        if key not in self.entries:
            entry = self.directory / str(len(self.entries))
            # A failed compilation must not publish an entry or reuse a
            # partially written path on the next attempt.
            entry.mkdir(parents=True, exist_ok=False)
            try:
                build_env = dict(env)
                if preceding:
                    build_env["LEAN_PATH"] = os.pathsep.join([str(destination), env["LEAN_PATH"]])
                compile_variant(root, build_env, entry, module, source)
                objects = self._objects(entry, module.name)
            except BaseException:
                shutil.rmtree(entry, ignore_errors=True)
                raise
            self.entries[key] = (entry, objects)
            self.compiled += 1
        else:
            entry, objects = self.entries[key]
            if self._objects(entry, module.name) != objects:
                raise ValueError("cached baseline artifacts changed")
            self.reused += 1
        entry, objects = self.entries[key]
        for relative in objects:
            target = destination / relative
            if target.exists():
                raise ValueError("baseline destination object already exists")
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(entry / relative, target)
        if self._objects(destination, module.name) != objects:
            raise ValueError("baseline artifact copy changed")


def compile_baseline(replies, compile_variant, root, env, destination, module, source, *, preceding=()):
    """Use the round pool, preserving the original standalone build path."""
    pool = getattr(replies, "baselines", None)
    if pool is not None:
        pool.materialize(compile_variant, root, env, destination, module, source, preceding=preceding)
    else:
        build_env = dict(env)
        if preceding:
            build_env["LEAN_PATH"] = os.pathsep.join([str(destination), env["LEAN_PATH"]])
        compile_variant(root, build_env, destination, module, source)
