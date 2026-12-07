"""Reject non-foundational axioms in every printed kernel report.

Lean wraps long reports across lines. Accept only the pinned Lean report
formats and the explicit foundational allowlist. This checks reported
declarations, not unreported definitions; public milestone endpoints
must be included in the source reports and blueprint link audit.
"""
import re
import sys
from pathlib import Path

ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
REPORT = re.compile(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", re.M)
EMPTY = re.compile(r"^'([^'\n]+)' does not depend on any axioms\s*$", re.M)


def audit(log: str) -> int:
    reports = list(REPORT.finditer(log))
    empty = list(EMPTY.finditer(log))
    if len(reports) != len(re.findall(r"^'[^'\n]+' depends on axioms:", log, re.M)):
        raise ValueError("Malformed or truncated Lean axiom report")
    for report in reports:
        name, body = report.groups()
        unexpected = {a.strip() for a in body.split(",") if a.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"Unauthorized axioms in {name}: {sorted(unexpected)}")
    return len(reports) + len(empty)


if __name__ == "__main__":
    try:
        for path in sys.argv[1:]:
            audit(Path(path).read_text())
    except ValueError as exc:
        raise SystemExit(str(exc))
