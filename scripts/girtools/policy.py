"""Route qualification by the complete Git tree delta, not truncated API file lists."""
import argparse
import os
from pathlib import Path
import re
import subprocess

from .project import ROOT
PRESENTATION = {
    "README.md", "CITATION.cff", "NOTICE", "LICENSE", "LICENSE-APACHE",
    "CONTRIBUTING.md", "blueprint/README.md", "blueprint/src/references.bib",
    "blueprint/src/print.tex", "blueprint/src/web.tex",
    ".github/workflows/blueprint.yml",
}
# Changes to the actual router fail closed; only its standalone test is exempt.
ROUTER = {"scripts/test_qualification_scope.py"}
INSPECTION_INPUTS = {
    "scripts/girtools/lean/Inspect.lean", "scripts/girtools/inspection.py",
    "scripts/girtools/acceptance.py", "scripts/inspect_proof.py",
    "scripts/test_declaration_closure.py", "scripts/test_statement_inventory.py",
    "scripts/test_acceptance_closure.py", "scripts/girtools/project.py",
    "scripts/verify.py", "lakefile.lean",
}
WORKFLOWS = {".github/workflows/kernel.yml", ".github/workflows/complexity-focused.yml"}
LINK = re.compile(r"\\lean\{([^}]+)\}")

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)

def linked_names(text):
    return {name.strip() for match in LINK.findall(text) for name in match.split(",")}

def execution_part(text):
    """Only routing edits may bypass a replay; preserve the kernel job body and workflow header."""
    before, separator, jobs = text.partition("\njobs:\n")
    if not separator or "\n  kernel:\n" not in "\n" + jobs:
        return None
    kernel = ("\n" + jobs).split("\n  kernel:\n", 1)[1]
    match = re.search(r"^    runs-on:", kernel, re.M)
    if not match:
        return None
    # Concurrency may move from workflow level to the actual kernel job.
    before = re.sub(r"\nconcurrency:\n(?:  [^\n]*\n?)+$", "", before).rstrip()
    return before, kernel[match.start():]

def requires_kernel(paths, read):
    for path in paths:
        if path.endswith(".lean"):
            return True
        if path in PRESENTATION or path in ROUTER:
            continue
        # Experiment-only Python and documentation have a separate smoke workflow.
        if path.startswith("experiments/") and path.endswith((".py", ".md")):
            continue
        if path in {"research/README.md", "research/contract/README.md",
                    ".github/workflows/experiments.yml"}:
            continue
        if path.startswith("blueprint/site/"):
            continue
        if path.startswith("docs/") and path.endswith(".md") and not path.startswith(("docs/verification/", "docs/milestones/")):
            continue
        if path.startswith("blueprint/src/chapters/") and path.endswith(".tex"):
            old, new = read(path)
            if linked_names(old) == linked_names(new):
                continue
        if path in WORKFLOWS:
            old, new = read(path)
            prior = execution_part(old)
            if prior is not None and prior == execution_part(new):
                continue
        # Unknown paths, proof tooling, build locks, vendor, evidence and changed
        # declaration links are deliberately fail-closed.
        return True
    return False

def requires_clean_replay(paths, read):
    """Reserve pre-merge clean replay for changes beyond ordinary proof development."""
    critical = {"GIR/Complexity/Composition/Acceptance.lean",
                "GIR/Complexity/Composition/PolyTFinalTheorem.lean"}
    for path in paths:
        if not requires_kernel([path], read):
            continue
        if path in critical or path.startswith("GIR/Contract/"):
            return True
        if path in {"GIR.lean", "GIRTests.lean"}:
            continue
        if path.endswith(".lean") and path.startswith(("GIR/", "GIRTests/")):
            continue
        return True
    return False

def inspection_required(paths):
    return bool(INSPECTION_INPUTS.intersection(paths))


def inspection_changed(base, head):
    if not base or set(base) == {"0"}:
        return True
    try:
        git("merge-base", "--is-ancestor", base, head)
        paths = [os.fsdecode(p) for p in git("diff", "--no-renames", "--name-only", "-z",
                                             base, head).split(b"\0") if p]
        return inspection_required(paths)
    except (OSError, subprocess.CalledProcessError, UnicodeError):
        return True


def classify(base, head, *, clean=False):
    if not base or set(base) == {"0"}:
        return True
    try:
        git("merge-base", "--is-ancestor", base, head)
        paths = [os.fsdecode(p) for p in git("diff", "--no-renames", "--name-only", "-z", base, head).split(b"\0") if p]
        def read(path):
            def at(ref):
                # Absent files (additions/deletions) have no declaration links.
                if not git("ls-tree", "-z", ref, "--", path):
                    return ""
                return git("show", f"{ref}:{path}").decode("utf-8")
            return at(base), at(head)
        return (requires_clean_replay if clean else requires_kernel)(paths, read)
    except (OSError, subprocess.CalledProcessError, UnicodeError):
        return True

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    needed = args.force or classify(args.base, args.head)
    value = "true" if needed else "false"
    reports = "true" if args.force or inspection_changed(args.base, args.head) else "false"
    full = "true" if args.force or classify(args.base, args.head, clean=True) else "false"
    print(f"full_required={full}")
    print(f"kernel_required={value}")
    print(f"inspection_required={reports}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write(f"kernel_required={value}\ninspection_required={reports}\nfull_required={full}\n")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            out.write("Lean qualification required.\n" if needed else
                      "No changed mathematical or kernel-execution inputs; existing proof evidence remains applicable. No new kernel replay claimed.\n")
