"""Reject new first-party source-policy violations."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FIRST = re.compile(r"^(?:GIR(?:Tests)?\.lean|(?:GIR|GIRTests|research/contract)/.+\.lean)$")
BYPASS = re.compile(
    r"^\s*set_option\s+(?:(?:weak\.)?linter\.\S+\s+false"
    r"|warningAsError\s+false|autoImplicit\s+true|relaxedAutoImplicit\s+true"
    r"|maxHeartbeats\s+0|warn\.\S+\s+false)\b"
)
LIMIT = re.compile(r"^\s*set_option\s+max(?:Heartbeats|RecDepth)\s+\d+\s*$")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def added_line_errors(diff):
    path = ""
    errors = []
    for line in diff.splitlines():
        if line.startswith("+++ b/"):
            path = line[6:]
        elif line.startswith("+++ /dev/null"):
            path = ""
        elif line.startswith("+") and FIRST.fullmatch(path):
            source = line[1:]
            if BYPASS.match(source):
                errors.append(f"{path}: new warning/implicit/heartbeat bypass: {source.strip()}")
            if LIMIT.match(source):
                errors.append(f"{path}: new unscoped elaboration limit; use set_option ... in")
            if "\t" in source or source.rstrip() != source:
                errors.append(f"{path}: added tab or trailing whitespace")
    return errors


def check_source(base):
    if not base or set(base) == {"0"}:
        raise SystemExit("Missing comparison base for source-quality check")
    git("merge-base", "--is-ancestor", base, "HEAD")
    errors = added_line_errors(git("diff", "--no-renames", "--no-ext-diff", "-U0", base, "HEAD", "--",
                                   "GIR", "GIRTests", "GIR.lean", "GIRTests.lean", "research/contract"))
    if errors:
        raise SystemExit("\n".join(errors))
    print("Source quality passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    args = parser.parse_args()
    check_source(args.base)
