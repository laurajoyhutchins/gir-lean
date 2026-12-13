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


def check():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = ROOT / manifest["packagesDir"]
    if packages != ROOT / ".lake/packages":
        raise SystemExit("Unexpected Lake package directory")
    for pkg in manifest["packages"]:
        name, rev = pkg["name"], pkg["rev"]
        if pkg["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise SystemExit(f"Unsupported cached package: {name}")
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            raise SystemExit(f"Unpinned dependency: {name}")
        path = packages / name
        if not path.is_dir() or path.is_symlink():
            raise SystemExit(f"Missing dependency checkout: {name}")
        if git(path, "rev-parse", "--show-toplevel") != str(path.resolve()):
            raise SystemExit(f"Unexpected dependency worktree: {name}")
        if git(path, "rev-parse", "HEAD") != rev:
            raise SystemExit(f"Dependency revision mismatch: {name}")
        if git(path, "status", "--porcelain", "--untracked-files=no"):
            raise SystemExit(f"Modified tracked dependency sources: {name}")
    print(f"Validated {len(manifest['packages'])} pinned dependency worktrees")


def run_logged(args, log):
    """Stream output while retaining the exact log for fail-closed audit."""
    log = Path(log)
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as stream:
        with subprocess.Popen(args, cwd=ROOT, stdout=subprocess.PIPE,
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


def compile_targets(targets, log):
    if not targets:
        raise ValueError("No Lean build targets")
    print("Lean build targets: " + ", ".join(targets), flush=True)
    run_logged(["lake", "--rehash", "build", *targets], log)
    subprocess.run(["git", "diff", "--exit-code", "--", "lake-manifest.json"],
                   cwd=ROOT, check=True)


def focused_check(targets, log_dir):
    if not targets:
        print("No changed Lean targets")
        return
    log_dir = Path(log_dir)
    # Lake rehashes source and dependency inputs; check the public and test
    # aggregators as well as every selected semantic consumer.
    compile_targets(sorted(set(targets) | {"GIR", "GIRTests"}), log_dir / "complexity.log")
    subprocess.run([sys.executable, "blueprint/checks/check_declarations.py"], cwd=ROOT, check=True)
    audit_targets = sorted(set(targets) | {"GIR.Complexity.Composition.PolyTFinalTheorem"})
    with tempfile.TemporaryDirectory(prefix="gir-focused-audit-") as tmp:
        audit = Path(tmp) / "FocusedAxioms.lean"
        audit.write_text(render("axioms", audit_targets, Project().modules))
        run_logged(["lake", "env", "lean", str(audit)], log_dir / "focused-axioms.log")
    validate_axioms([log_dir / "complexity.log", log_dir / "focused-axioms.log"])
    subprocess.run(["lake", "env", sys.executable, str(ROOT / "scripts/verify.py"),
                    "fixtures", "--targets-file", str(write_targets(log_dir, targets))],
                   cwd=ROOT, check=True)


def write_targets(directory, targets):
    path = Path(directory) / "gir-targets.txt"
    path.write_text("\n".join(targets) + "\n")
    return path
