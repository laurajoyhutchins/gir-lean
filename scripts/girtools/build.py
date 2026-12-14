"""Check cached dependency worktrees against the committed Lake lockfile."""
import json
from pathlib import Path
import re
import subprocess
import os
import sys
import tempfile
from .axioms import validate as validate_axioms

from .project import ROOT, Project
from .inspection import render


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def observe_dependencies(root=ROOT):
    """Observe the current checkout, never trust the lockfile alone."""
    root = Path(root).resolve()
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


def check(root=ROOT, receipts=None, context=None, observations=None):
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


def run_logged(args, log, root=ROOT):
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


def standalone_targets():
    targets = ["GIR", "GIRTests", "OAI"]
    if (ROOT / "vendor/anthropic/AnthropicProbe.lean").is_file():
        targets.append("AnthropicProbe")
    return targets


def compile_targets(targets, log, root=ROOT):
    if not targets:
        raise ValueError("No Lean build targets")
    print("Lean build targets: " + ", ".join(targets), flush=True)
    run_logged(["lake", "--rehash", "build", *targets], log, root)
    subprocess.run(["git", "diff", "--exit-code", "--", "lake-manifest.json"],
                   cwd=root, check=True)


def focused_check(targets, log_dir):
    if not targets:
        print("No changed Lean targets")
        return
    log_dir = Path(log_dir)
    compile_targets(targets, log_dir / "complexity.log")
    with tempfile.TemporaryDirectory(prefix="gir-focused-audit-") as tmp:
        audit = Path(tmp) / "FocusedAxioms.lean"
        audit.write_text(render("axioms", targets, Project().modules))
        run_logged(["lake", "env", "lean", str(audit)], log_dir / "focused-axioms.log")
    validate_axioms([log_dir / "complexity.log", log_dir / "focused-axioms.log"])
    subprocess.run(["lake", "env", sys.executable, str(ROOT / "scripts/verify.py"),
                    "fixtures", "--targets-file", str(write_targets(log_dir, targets))],
                   cwd=ROOT, check=True)


def write_targets(directory, targets):
    path = Path(directory) / "gir-targets.txt"
    path.write_text("\n".join(targets) + "\n")
    return path
