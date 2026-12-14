"""Input-keyed static verification, sharing the ordinary obligation bank.

Synthetic tooling tests use a smaller input domain than the mathematical
source validators. Unknown tests must be classified explicitly before caching.
"""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import platform
import subprocess
import sys

from . import boundaries, vendor
from .replay_cache import digest, file_hash

STATIC_TESTS = ("test_project.py", "test_replay.py", "test_focused_targets.py",
                "test_acceptance_closure.py", "test_lean_quality.py",
                "test_live_verification.py", "test_obligations.py",
                "test_preflight.py", "test_external_preparation.py", "test_external_graph.py")
INSPECTOR_TESTS = ("test_declaration_closure.py", "test_statement_inventory.py",
                   "test_complexity_profile.py")
SKIP = {".git", ".lake", ".venv", "__pycache__"}


def capture(check):
    output = StringIO()
    with redirect_stdout(output):
        check()
    result = output.getvalue()
    print(result, end="", flush=True)
    return result


def run_test(root, name):
    result = subprocess.run([sys.executable, str(root / "scripts" / name)],
                            cwd=root, check=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    return result.stdout


def file_records(root, paths):
    records = {}
    for path in sorted(set(paths)):
        if path.is_symlink() or not path.is_file() or path.resolve() != path:
            raise ValueError("unsupported preflight input: " + str(path))
        records[path.relative_to(root).as_posix()] = file_hash(path)
    return records


def walk(root):
    for directory, children, files in os.walk(root, followlinks=False):
        children[:] = sorted(n for n in children if n not in SKIP)
        for name in children:
            if (Path(directory) / name).is_symlink():
                raise ValueError("symlink in verification input tree")
        for name in files:
            yield Path(directory) / name


def tool_inputs(root):
    root = Path(root).resolve()
    # Bind all maintained tooling, including synthetic test sources and Lean
    # inspector templates; do not infer a partial Python import graph.
    paths = [p for p in walk(root / "scripts") if p.suffix != ".pyc"]
    paths += [root / "lean-toolchain", root / "lakefile.lean",
              root / "lake-manifest.json", root / ".gitignore"]
    return digest({"files": file_records(root, paths),
                   "python": [sys.version, sys.executable, platform.platform()],
                   "lean": subprocess.check_output(["lean", "--version"], cwd=root, text=True),
                   "git": subprocess.check_output(["git", "--version"], text=True),
                   # Values are hashed, never persisted as environment text.
                   "environment": digest({k: v for k, v in os.environ.items()
                       if k.startswith(("LEAN_", "ELAN_", "PYTHON", "GIT_", "LC_"))
                       or k in {"PATH", "HOME", "LANG", "TZ"}}),
                   "git_config": digest(subprocess.check_output(
                       ["git", "-C", str(root), "config", "--list", "-z"]).hex())})


def source_inputs(root):
    root = Path(root).resolve()
    # Match the source validator's actual inventory, including ignored Lean
    # sources outside excluded build directories and all vendor provenance.
    paths = [p for p in walk(root) if p.suffix == ".lean"
             or p.is_relative_to(root / "vendor")]
    paths += [root / "docs/verification/frozen-acceptance-source-manifest.json"]
    return digest(file_records(root, paths))


def validate_sources(project):
    vendor.main(project.root)
    deps, _ = boundaries.validate(project)
    print(f"Validated dependency boundaries for {len(deps)} modules")


class Preflight:
    def __init__(self, project, receipts):
        self.project, self.receipts = project, receipts
        self.root = project.root
        self.tools = tool_inputs(self.root)
        self.sources = source_inputs(self.root)

    def run(self):
        self.receipts.run_input("source-policy", [self.tools, self.sources],
                                lambda: capture(lambda: validate_sources(self.project)))
        for name in (*STATIC_TESTS, *INSPECTOR_TESTS):
            self.receipts.run_input("static:" + name, self.tools,
                                    lambda name=name: run_test(self.root, name))

    def validate_current(self):
        if self.tools != tool_inputs(self.root) or self.sources != source_inputs(self.root):
            raise RuntimeError("preflight inputs changed during qualification")
