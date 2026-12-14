"""Run executable-only regressions against the selected Lean object environment."""
import argparse
from pathlib import Path
import subprocess
from lean_verification.resources import lean_command
import tempfile

from .project import ROOT
FIXTURES = {
    "GIRTests.Geographic": "runChecks",
    "GIRTests.PolyTWitness": "GIRTests.PolyTWitness.runChecks",
}


def select_fixtures(targets=None):
    if targets is None or "GIRTests" in targets:
        return list(FIXTURES.items())
    return [(module, check) for module, check in FIXTURES.items() if module in targets]


def run_fixtures(targets=None, env=None, capture=False):
    selected = select_fixtures(targets)
    if not selected:
        return
    # Evaluate the compiled fixture definitions, not their source modules.
    # The caller supplies the fresh replay LEAN_PATH or Lake's focused environment.
    with tempfile.TemporaryDirectory(prefix="gir-fixtures-") as tmp:
        driver = Path(tmp) / "Fixtures.lean"
        driver.write_text(
            "".join(f"import {module}\n" for module, _ in selected)
            + "".join(f"#eval {check}\n" for _, check in selected)
        )
        print("Running executable fixtures: " + ", ".join(m for m, _ in selected), flush=True)
        result = subprocess.run(lean_command(str(driver)), cwd=ROOT, env=env, check=True,
                                stdout=subprocess.PIPE if capture else None,
                                stderr=subprocess.STDOUT if capture else None, text=True)
        if capture:
            print(result.stdout, end="", flush=True)
            return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets-file", type=Path)
    args = parser.parse_args()
    targets = set(args.targets_file.read_text().splitlines()) if args.targets_file else None
    run_fixtures(targets)
