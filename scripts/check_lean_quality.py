"""Ratchet first-party Lean warnings and reject new source-policy violations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ".github/ci/lean-warning-baseline.json"
FIRST = re.compile(r"^(?:GIR(?:Tests)?\.lean|(?:GIR|GIRTests|research/contract)/.+\.lean)$")
WARNING = re.compile(r"^warning: (.+\.lean):(\d+):(\d+): (.*)$")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
TIMESTAMP = re.compile(r"^\d{4}-\d\d-\d\dT\S+Z ")
BYPASS = re.compile(
    r"^\s*set_option\s+(?:(?:weak\.)?linter\.\S+\s+false"
    r"|warningAsError\s+false|autoImplicit\s+true|relaxedAutoImplicit\s+true"
    r"|maxHeartbeats\s+0|warn\.\S+\s+false)\b"
)
LIMIT = re.compile(r"^\s*set_option\s+max(?:Heartbeats|RecDepth)\s+\d+\s*$")


def warnings(log):
    """Ignore line drift; distinguish unused simp arguments and count occurrences."""
    lines = [ANSI.sub("", TIMESTAMP.sub("", line)) for line in log.splitlines()]
    seen = set()
    counts = Counter()
    for i, line in enumerate(lines):
        match = WARNING.match(line)
        if not match:
            continue
        path, row, col, message = match.groups()
        if Path(path).is_absolute():
            try:
                path = str(Path(path).relative_to(ROOT))
            except ValueError:
                continue
        if not FIRST.fullmatch(path):
            continue
        message = message.strip()
        if message == "This simp argument is unused:" and i + 1 < len(lines):
            message += " " + lines[i + 1].strip()
        identity = (path, row, col, message)
        if identity not in seen:
            seen.add(identity)
            counts[f"{path} | {message}"] += 1
    return counts


def load_baseline(text):
    data = json.loads(text)["warnings"]
    if not isinstance(data, dict) or any(
        not isinstance(k, str) or type(v) is not int or v <= 0
        for k, v in data.items()
    ):
        raise ValueError("Invalid warning baseline")
    return Counter(data)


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
        raise SystemExit("Missing comparison base for quality ratchet")
    git("merge-base", "--is-ancestor", base, "HEAD")
    current = load_baseline((ROOT / BASELINE).read_text())
    # Initial introduction has no baseline in the base tree. All subsequent
    # changes must reduce, never expand, its warning allowances.
    if git("ls-tree", base, "--", BASELINE).strip():
        previous = load_baseline(git("show", f"{base}:{BASELINE}"))
        increases = current - previous
        if increases:
            raise SystemExit(f"Warning baseline expanded: {dict(increases)}")
    errors = added_line_errors(git("diff", "--no-renames", "--no-ext-diff", "-U0", base, "HEAD", "--",
                                   "GIR", "GIRTests", "GIR.lean", "GIRTests.lean", "research/contract"))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Source quality passed; {sum(current.values())} permitted warning occurrences.")


def check_log(path, complete=False):
    actual = warnings(Path(path).read_text())
    allowed = load_baseline((ROOT / BASELINE).read_text())
    excess = actual - allowed
    if excess:
        raise SystemExit("New first-party Lean warnings:\n" + "\n".join(
            f"{n} × {key}" for key, n in sorted(excess.items())))
    if complete and actual != allowed:
        retired = allowed - actual
        print("Unused baseline allowances (remove after confirming the clean build):")
        for key, n in sorted(retired.items()):
            print(f"{n} × {key}")
    print(f"Observed {sum(actual.values())} first-party warning occurrences; no regression.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--base")
    group.add_argument("--log")
    parser.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    if args.base is not None:
        check_source(args.base)
    else:
        check_log(args.log, args.complete)
