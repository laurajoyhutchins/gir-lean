"""Route qualification by the complete Git tree delta, not truncated API file lists."""
import argparse
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PRESENTATION = {
    "README.md", "CITATION.cff", "NOTICE", "LICENSE", "LICENSE-APACHE",
    "CONTRIBUTING.md", "blueprint/README.md", "blueprint/src/references.bib",
    "blueprint/src/print.tex", "blueprint/src/web.tex",
    ".github/workflows/blueprint.yml",
}
ROUTER = {".github/ci/qualification_scope.py", ".github/ci/test_qualification_scope.py"}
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
        # Independent experiment code is covered by its own smoke workflow.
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

def classify(base, head):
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
        return requires_kernel(paths, read)
    except (OSError, subprocess.CalledProcessError, UnicodeError):
        return True

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    needed = args.force or classify(args.base, args.head)
    value = "true" if needed else "false"
    print(f"kernel_required={value}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write(f"kernel_required={value}\n")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            out.write("Lean qualification required.\n" if needed else
                      "No changed mathematical or kernel-execution inputs; existing proof evidence remains applicable. No new kernel replay claimed.\n")
