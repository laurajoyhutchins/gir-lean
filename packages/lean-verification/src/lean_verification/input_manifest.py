"""Immutable captured input manifest for one verification transaction."""
from dataclasses import dataclass
import os
from pathlib import Path
import platform
import subprocess
import sys
from types import MappingProxyType

from .replay_cache import digest, file_hash, native_executable, native_call

SKIP = {".git", ".lake", ".venv", "__pycache__"}


def walk(root):
    for directory, children, files in os.walk(root, followlinks=False):
        children[:] = sorted(n for n in children if n not in SKIP)
        for name in children:
            if (Path(directory) / name).is_symlink():
                raise ValueError("symlink in verification input tree")
        for name in files:
            yield Path(directory) / name


def hashes(root, paths):
    records = {}
    for name in sorted(paths):
        path = root / name
        if path.is_symlink() or not path.is_file() or path.resolve() != path:
            raise ValueError("unsupported verification input: " + name)
        records[name] = file_hash(path)
    return records


def runtime(root):
    return {"python": [sys.version, sys.executable, platform.platform()],
            "lean": subprocess.check_output(["lean", "--version"], cwd=root, text=True).strip(),
            "git": subprocess.check_output(["git", "--version"], text=True),
            "environment": digest({k: v for k, v in os.environ.items()
                if k.startswith(("LEAN_", "ELAN_", "PYTHON", "GIT_", "LC_"))
                or k in {"PATH", "HOME", "LANG", "TZ"}}),
            "lean_environment": {k: v for k, v in os.environ.items()
                if k.startswith("LEAN_") and k not in {"LEAN_PATH", "LEAN_SRC_PATH"}},
            "git_config": digest(subprocess.check_output(
                ["git", "-C", str(root), "config", "--list", "-z"]).hex())}


@dataclass(frozen=True)
class InputManifest:
    root: Path
    files: object
    tracked: frozenset
    source: frozenset
    tools: frozenset
    replay: frozenset
    environment: object
    policy: object = None
    identities: tuple | None = None
    replay_overrides: object = None

    @classmethod
    def capture(cls, root, *, policy=None):
        root = Path(root).resolve()
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=root)
        native = native_executable()
        if native is not None:
            observed = native_call(native, dict(operation="inventory", root=str(root),
                                   hosted=os.getenv("GITHUB_ACTIONS") == "true", skip=sorted(SKIP)))
            tracked = frozenset(observed["tracked"])
            inventory = set(observed["inventory"])
        else:
            if os.getenv("GITHUB_ACTIONS") == "true":
                if git("status", "--porcelain", "--untracked-files=all"):
                    raise ValueError("hosted replay requires a clean committed checkout")
            elif git("ls-files", "--others", "--exclude-standard", "-z"):
                raise ValueError("stage new replay inputs or remove untracked files before local replay")
            tracked = frozenset(os.fsdecode(p) for p in git("ls-files", "-z").split(b"\0") if p)
            inventory = {p.relative_to(root).as_posix() for p in walk(root)}
        environment = runtime(root)
        # Bind the actual installed engine, even if it lives outside the checkout.
        engine = Path(__file__).resolve().parent
        environment["engine"] = digest({p.relative_to(engine).as_posix(): file_hash(p)
            for p in sorted(engine.rglob("*")) if p.is_file() and p.suffix in {".py", ".lean"}})
        identities = None
        overrides = {}
        if policy is not None:
            result = policy(root, tracked, inventory)
            scope = result[:3]
            if len(result) == 4:
                overrides = result[3]
        if native is not None:
            environment["native_executable"] = file_hash(native)
            request = dict(operation="manifest", root=str(root), tracked=sorted(tracked),
                           inventory=sorted(inventory), environment=environment)
            if policy is not None:
                sources, tools, replay = scope
                request["scope"] = dict(source=sorted(sources), tools=sorted(tools), replay=sorted(replay))
            observed = native_call(native, request)
            sources, tools, replay = (frozenset(observed[k]) for k in ("source", "tools", "replay"))
            records = observed["files"]
            if set(records) != sources | tools | replay:
                raise RuntimeError("native input hash coverage mismatch")
            identities = (observed["source_key"], observed["tool_key"])
        else:
            if policy is None:
                sources = frozenset(p for p in inventory if p.endswith(".lean"))
                replay = tracked
                tools = frozenset(p for p in tracked if p not in sources)
                required = {"lean-toolchain", "lake-manifest.json", "lean-verification.json"}
                if not required <= tracked or len({"lakefile.lean", "lakefile.toml"} & tracked) != 1:
                    raise ValueError("track toolchain, Lake configuration/lock, and verification configuration")
            else:
                sources, tools, replay = scope
            records = hashes(root, sources | tools | replay)
        for path, (captured, _) in overrides.items():
            if path not in replay or records.get(path) != captured:
                raise RuntimeError("replay identity input changed during capture: " + path)
        return cls(root, MappingProxyType(records), tracked, sources, tools, replay,
                   MappingProxyType(environment), policy, identities,
                   MappingProxyType({p: key for p, (_, key) in overrides.items()}))

    def select(self, paths):
        return {p: self.files[p] for p in sorted(paths)}

    @property
    def tool_key(self):
        if self.identities is not None:
            return self.identities[1]
        return digest({"files": self.select(self.tools), "runtime": dict(self.environment)})

    @property
    def source_key(self):
        if self.identities is not None:
            return self.identities[0]
        return digest(self.select(self.source))

    def validate_current(self):
        if type(self).capture(self.root, policy=self.policy) != self:
            raise RuntimeError("verification input manifest changed")
