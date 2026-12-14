"""Reject admissions and nonstandard axioms in the reported kernel audit."""
import re
import sys
from pathlib import Path
def validate(paths):
    logs = "\n".join(Path(p).read_text() for p in paths)
    if re.search(r"sorryAx|declaration uses .sorry.|PANIC|invalid index", logs):
        raise SystemExit("Unqualified declaration or runtime error")
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", logs)
    if not reports:
        raise SystemExit("Missing axiom audit")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in reports:
        found = {x.strip() for x in report.split(",") if x.strip()}
        if found - allowed:
            raise SystemExit("Unexpected axiom(s): " + str(found - allowed))
    print(f"Checked {len(reports)} transitive axiom reports")


def main():
    validate(sys.argv[1:])
