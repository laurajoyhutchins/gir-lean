"""GIR package build policy."""
from pathlib import Path
import subprocess
import sys
import tempfile
from lean_verification import build as engine
from lean_verification.build import git, observe_dependencies, validate_dependency
from lean_verification.axioms import validate as validate_axioms
from .project import ROOT, Project
from .inspection import render


def check(root=ROOT, receipts=None, context=None, observations=None):
    return engine.check(root, receipts, context, observations)


def compile_targets(targets, log, root=ROOT):
    return engine.compile_targets(targets, log, root)


def run_logged(args, log, root=ROOT):
    return engine.run_logged(args, log, root)


def standalone_targets():
    from lean_verification.workspace import load_workspace
    return sorted(row["name"] for row in load_workspace(ROOT)["libraries"])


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
    from declaration_inventory import check_reviewed
    print(check_reviewed(targets=targets), end="", flush=True)
    subprocess.run(["lake", "env", sys.executable, str(ROOT / "scripts/verify.py"),
                    "fixtures", "--targets-file", str(write_targets(log_dir, targets))],
                   cwd=ROOT, check=True)


def write_targets(directory, targets):
    path = Path(directory) / "gir-targets.txt"
    path.write_text("\n".join(targets) + "\n")
    return path
