"""Route qualification by the complete Git tree delta, not truncated API file lists."""
import argparse
import ast
import os
from pathlib import Path
import re
import subprocess

from .project import ROOT
from .config import CONFIG_NAME, operational_delta
PRESENTATION = {
    "README.md", "CITATION.cff", "NOTICE", "LICENSE", "LICENSE-APACHE",
    "CONTRIBUTING.md", "AGENTS.md", "scripts/README.md", "blueprint/README.md", "blueprint/src/references.bib",
    "blueprint/src/print.tex", "blueprint/src/web.tex",
    ".github/workflows/blueprint.yml",
}
# Changes to the actual router fail closed; only its standalone test is exempt.
ROUTER = {"scripts/test_qualification_scope.py"}
INSPECTION_INPUTS = {
    "packages/lean-verification/src/lean_verification/lean/Inspect.lean", "scripts/girtools/inspection.py",
    "scripts/girtools/acceptance.py", "scripts/inspect_proof.py",
    "scripts/test_declaration_closure.py", "scripts/test_statement_inventory.py",
    "scripts/test_acceptance_closure.py", "scripts/girtools/project.py",
    "packages/lean-verification/src/lean_verification/inspection.py",
    "scripts/verify.py", "lakefile.lean",
}
WORKFLOWS = {".github/workflows/kernel.yml"}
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
        if path == CONFIG_NAME:
            if operational_delta(*read(path)):
                continue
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


# Changes to these definitions can change what acceptance means, not just
# how a proof is assembled. Be conservative at the file level.
FULL_PREFIXES = ("GIR/Contract/", "GIR/CNF/", "GIR/Foundations/", "vendor/")
FULL_FILES = {"GIR.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain", "lean-release-lock.toml"}
FULL_FILES.update("GIR/Complexity/Composition/" + name + ".lean" for name in (
    "Acceptance", "PolyTFinalTheorem", "PolyTFrozenLowering", "ContractMachine",
    "BooleanStackLowering", "ContractAnswer", "ContractGIRBridge",
    "ConstructiveHost", "ETHInput", "ETHCorollary", "ConventionalETH"))
FULL_FILES.update("GIR/Complexity/Asymptotics/" + name + ".lean"
                  for name in ("ETHRate", "UniformResources"))
BOUNDARIES = "scripts/girtools/boundaries.py"


def replacement_metadata_only(old, new, paths):
    """Only additive, literal retirement mappings may use incremental qualification.

    The existing validator still checks that retired modules are absent and
    successors belong to the public closure. No existing mapping or policy
    code may change under this exception.
    """
    def split(source):
        tree = ast.parse(source)
        nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assign)
                 and any(isinstance(t, ast.Name) and t.id == "acceptance_replacements"
                         for t in n.targets)]
        if len(nodes) != 1 or not isinstance(nodes[0].value, ast.Dict):
            raise ValueError("missing literal retirement table")
        node = nodes[0]
        pairs = [(ast.literal_eval(k), ast.literal_eval(v))
                 for k, v in zip(node.value.keys, node.value.values)]
        if any(not isinstance(k, str) or not isinstance(v, str)
               or not k.startswith("GIR.") or not v.startswith("GIR.")
               for k, v in pairs) or len(dict(pairs)) != len(pairs):
            raise ValueError("invalid retirement table")
        node.value = ast.Dict(keys=[], values=[])
        return ast.dump(tree), dict(pairs)

    try:
        before, a = split(old)
        after, b = split(new)
        added = b.keys() - a.keys()
        if before != after or not added or any(b.get(k) != v for k, v in a.items()):
            return False
        return all(k.replace(".", "/") + ".lean" in paths
                   and b[k].replace(".", "/") + ".lean" in paths for k in added)
    except (ValueError, SyntaxError, TypeError):
        return False


def qualification_mode(paths, read):
    """static < focused < full; unknown changes fail closed."""
    mode = "static"
    paths = set(paths)
    for path in sorted(paths):
        if path in WORKFLOWS:
            return "full"
        if not requires_kernel([path], read):
            continue
        if path in FULL_FILES or path.startswith(FULL_PREFIXES):
            return "full"
        if path == BOUNDARIES and replacement_metadata_only(*read(path), paths):
            mode = "focused"
        elif path == "GIRTests.lean" or (path.startswith(("GIR/", "GIRTests/"))
                                         and path.endswith(".lean")):
            mode = "focused"
        elif path.startswith("blueprint/src/chapters/") and path.endswith(".tex"):
            mode = "focused"
        else:
            return "full"
    return mode


def classify_mode(base, head):
    if not base or set(base) == {"0"}:
        return "full"
    try:
        git("merge-base", "--is-ancestor", base, head)
        paths = [os.fsdecode(p) for p in git("diff", "--no-renames", "--name-only", "-z",
                                             base, head).split(b"\0") if p]
        def read(path):
            def at(ref):
                entry = git("ls-tree", "-z", ref, "--", path)
                if not entry:
                    return ""
                if path == CONFIG_NAME and not entry.startswith(b"100644 blob "):
                    raise ValueError("operational configuration must be a regular tracked file")
                return git("show", f"{ref}:{path}").decode("utf-8")
            return at(base), at(head)
        return qualification_mode(paths, read)
    except (OSError, subprocess.CalledProcessError, UnicodeError, ValueError):
        return "full"


def classify(base, head):
    return classify_mode(base, head) != "static"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--reuse-merge", action="store_true",
                        help="on main push only: reuse an exact successful PR receipt")
    parser.add_argument("--reuse-pr-update", action="store_true",
                        help="reuse an exact successful receipt on a tree-identical PR branch update")
    args = parser.parse_args()
    mode = "full" if args.force else classify_mode(args.base, args.head)
    receipt = None
    if args.reuse_merge and mode != "static" and not args.force:
        from .receipts import find_merge_receipt
        receipt = find_merge_receipt(args.base, args.head, mode)
        if receipt:
            print(f"Reusing {receipt['evidence']['mode']} qualification from run {receipt['evidence']['run_id']}")
            mode = "reused"
        else:
            # A direct push, squash, changed merge tree or missing evidence is
            # not an already-qualified merge. Re-anchor the baseline.
            mode = "full"
    if args.reuse_pr_update and mode != "static":
        from .receipts import find_pr_update_receipt
        receipt = find_pr_update_receipt(args.base, args.head, mode)
        if receipt:
            print(f"Reusing exact branch-update qualification from run {receipt['evidence']['run_id']}")
            mode = "reused-pr"
    needed = mode in {"focused", "full"}
    value = "true" if needed else "false"
    reports = "true" if needed and (args.force or inspection_changed(args.base, args.head)) else "false"
    print(f"qualification_mode={mode}")
    print(f"kernel_required={value}")
    print(f"inspection_required={reports}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write(f"qualification_mode={mode}\nkernel_required={value}\ninspection_required={reports}\n")
            if mode in {"reused", "reused-pr"}:
                out.write(f"receipt_run_id={receipt['evidence']['run_id']}\nreceipt_attempt={receipt['evidence']['attempt']}\n")
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            out.write(f"Qualification mode: **{mode}**.\n")
            if not needed:
                out.write("No new kernel replay claimed.\n")
