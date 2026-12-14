"""Immutable captured input manifest for one verification transaction."""
from dataclasses import dataclass
import os
from pathlib import Path
import platform
import subprocess
import sys
from types import MappingProxyType

from .replay_cache import digest, file_hash
from .config import CONFIG_NAME, compatibility_key, load

SKIP = {".git", ".lake", ".venv", "__pycache__"}
TOOL_FILES = {"lean-toolchain", "lakefile.lean", "lake-manifest.json", ".gitignore", CONFIG_NAME, "lean-release-lock.toml"}
FROZEN = "docs/verification/frozen-acceptance-source-manifest.json"


def walk(root):
    for directory, children, files in os.walk(root, followlinks=False):
        children[:] = sorted(n for n in children if n not in SKIP)
        for name in children:
            if (Path(directory) / name).is_symlink():
                raise ValueError("symlink in verification input tree")
        for name in files:
            yield Path(directory) / name


def source_paths(root):
    return {p.relative_to(root).as_posix() for p in walk(root)
            if p.suffix == ".lean" or p.is_relative_to(root / "vendor")} | {FROZEN}


def tool_paths(root):
    return {p.relative_to(root).as_posix() for p in walk(root / "scripts")
            if p.suffix != ".pyc"} | TOOL_FILES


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
    generic: bool = False
    config_identity: str | None = None

    @classmethod
    def capture(cls, root, *, generic=False):
        root = Path(root).resolve()
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=root)
        if os.getenv("GITHUB_ACTIONS") == "true":
            if git("status", "--porcelain", "--untracked-files=all"):
                raise ValueError("hosted replay requires a clean committed checkout")
        elif git("ls-files", "--others", "--exclude-standard", "-z"):
            raise ValueError("stage new replay inputs or remove untracked files before local replay")
        tracked = frozenset(os.fsdecode(p) for p in git("ls-files", "-z").split(b"\0") if p)
        inventory = {p.relative_to(root).as_posix() for p in walk(root)}
        if generic:
            # No GIR presentation exemptions in an unknown project. Bind every
            # tracked non-module file, including arbitrary build/check inputs.
            sources = frozenset(p for p in inventory if p.endswith(".lean"))
            replay = tracked
            tools = frozenset(p for p in tracked if p not in sources)
            required = {"lean-toolchain", "lake-manifest.json", "lean-verification.json"}
            if not required <= tracked or len({"lakefile.lean", "lakefile.toml"} & tracked) != 1:
                raise ValueError("track toolchain, Lake configuration/lock, and verification configuration")
        else:
            from .policy import requires_kernel
            sources = frozenset({p for p in inventory if p.endswith(".lean")
                                 or p.startswith("vendor/")} | {FROZEN})
            tools = frozenset({p for p in inventory if p.startswith("scripts/")
                               and not p.endswith(".pyc")} | TOOL_FILES)
            replay = frozenset(p for p in tracked
                               if requires_kernel([p], lambda _: ("", ""))
                               or p.startswith((".github/workflows/", "blueprint/src/chapters/")))
            if CONFIG_NAME not in tracked:
                raise ValueError("untracked operational configuration")
            replay = replay | {CONFIG_NAME}
        records = hashes(root, sources | tools | replay)
        config_identity = None
        if not generic:
            config_identity = compatibility_key(load(root / CONFIG_NAME))
            if file_hash(root / CONFIG_NAME) != records[CONFIG_NAME]:
                raise RuntimeError("configuration changed during manifest capture")
        environment = runtime(root)
        if generic:
            # The verifier may be installed outside the checkout.
            engine = Path(__file__).resolve().parent
            environment["engine"] = digest({p.relative_to(engine).as_posix(): file_hash(p)
                for p in sorted(engine.rglob("*")) if p.is_file() and p.suffix in {".py", ".lean"}})
        return cls(root, MappingProxyType(records), tracked, sources, tools, replay,
                   MappingProxyType(environment), generic, config_identity)

    def select(self, paths):
        return {p: self.files[p] for p in sorted(paths)}

    @property
    def tool_key(self):
        return digest({"files": self.select(self.tools), "runtime": dict(self.environment)})

    @property
    def source_key(self):
        return digest(self.select(self.source))

    def validate_current(self):
        if InputManifest.capture(self.root, generic=self.generic) != self:
            raise RuntimeError("verification input manifest changed")
