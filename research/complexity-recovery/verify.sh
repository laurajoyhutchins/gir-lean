#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
workspace="${1:?provide a fresh workspace path}"
python3 "$here/prepare.py" "$workspace"
cd "$workspace"
lean --version
lake update
lake exe cache get
lake build Recovery 2>&1 | tee build.log
lake env lean Recovery.lean 2>&1 | tee axioms.log
# Reject unproved declarations and nonstandard transitive axioms at the audited roots.
python3 - <<'PY'
import re
from pathlib import Path
logs = Path("build.log").read_text() + "\n" + Path("axioms.log").read_text()
if re.search(r"sorryAx|declaration uses .sorry.|PANIC|invalid index", logs):
    raise SystemExit("unqualified declaration or runtime error")
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", logs)
if not reports:
    raise SystemExit("missing axiom audit")
for report in reports:
    found = {x.strip() for x in report.split(",") if x.strip()}
    if found - allowed:
        raise SystemExit("unexpected axiom(s): " + str(found - allowed))
print("Axiom audit passed for reported declarations")
PY
