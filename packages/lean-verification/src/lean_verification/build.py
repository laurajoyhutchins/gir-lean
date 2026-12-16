"""Check cached dependency worktrees against the committed Lake lockfile."""
import json
from pathlib import Path
import re
import subprocess
from .resources import lake_command


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def observe_dependencies(root=Path.cwd()):
    """Observe the current checkout, never trust the lockfile alone."""
    root = Path(root).resolve()
    from .replay_cache import native_executable, native_call
    native = native_executable()
    if native is not None:
        return native_call(native, dict(operation="packages", root=str(root)))
    manifest = json.loads((root / "lake-manifest.json").read_text())
    packages = root / manifest["packagesDir"]
    if packages != root / ".lake/packages":
        raise SystemExit("Unexpected Lake package directory")
    seen = set()
    observations = {}
    for pkg in manifest["packages"]:
        name, rev = pkg["name"], pkg["rev"]
        if (pkg["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_-]+", name)
                or name in seen):
            raise SystemExit(f"Unsupported cached package: {name}")
        seen.add(name)
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            raise SystemExit(f"Unpinned dependency: {name}")
        path = packages / name
        if not path.is_dir() or path.is_symlink() or path.resolve() != path:
            raise SystemExit(f"Missing or redirected dependency checkout: {name}")
        # One Git status supplies both the current commit and tracked changes.
        status = git(path, "status", "--porcelain=v2", "--branch",
                     "--untracked-files=no")
        lines = status.splitlines()
        heads = [line.removeprefix("# branch.oid ") for line in lines
                 if line.startswith("# branch.oid ")]
        if len(heads) != 1:
            raise SystemExit(f"Missing dependency HEAD: {name}")
        observations[name] = {"expected": rev, "head": heads[0],
            "own_worktree": git(path, "rev-parse", "--show-toplevel") == str(path),
            "clean": not any(not line.startswith("# ") for line in lines),
            "package": pkg}
    return observations


def validate_dependency(name, observation):
    if not observation["own_worktree"]:
        raise SystemExit(f"Unexpected dependency worktree: {name}")
    if observation["head"] != observation["expected"]:
        raise SystemExit(f"Dependency revision mismatch: {name}")
    if not observation["clean"]:
        raise SystemExit(f"Modified tracked dependency sources: {name}")
    return f"Validated pinned dependency: {name}\n"


def check(root=Path.cwd(), receipts=None, context=None, observations=None):
    if observations is None:
        observations = observe_dependencies(root)
    for name, observation in observations.items():
        if receipts is None:
            validate_dependency(name, observation)
        else:
            if context is None:
                raise ValueError("dependency receipts require verification context")
            receipts.run_input("dependency:" + name, [context, observation],
                               lambda name=name, observation=observation:
                                   validate_dependency(name, observation))
    print(f"Validated {len(observations)} pinned dependency worktrees")
    return observations


def run_logged(args, log, root=Path.cwd()):
    """Stream output while retaining the exact log for fail-closed audit."""
    log = Path(log)
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as stream:
        with subprocess.Popen(args, cwd=root, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, bufsize=1) as proc:
            for line in proc.stdout:
                stream.write(line)
                print(line, end="", flush=True)
            if proc.wait():
                raise subprocess.CalledProcessError(proc.returncode, args)


def compile_targets(targets, log, root=Path.cwd(), *, no_cache=False):
    if not targets:
        raise ValueError("No Lean build targets")
    print("Lean build targets: " + ", ".join(targets), flush=True)
    flags = ["--rehash", "--fail-fast", *(["--no-cache"] if no_cache else [])]
    run_logged(lake_command(*flags, "build", *targets), log, root)
    subprocess.run(["git", "diff", "--exit-code", "--", "lake-manifest.json"],
                   cwd=root, check=True)
