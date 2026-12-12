#!/usr/bin/env python3
"""Apply only reviewed toolchain-compatibility changes to the staged sources."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
cases = root / "vendor/anthropic/ToTuring/Closure/Cases.lean"
source = cases.read_text()
# Lean 4.37 adds a root doc elaborator named code; the existing
# unqualified terms here all refer to TM.code, not that elaborator.
new, count = re.subn(r"(?<![\w.])code(?![\w])", "TM.code", source)
if count != 20:
    raise RuntimeError(f"Unexpected Cases.lean patch count: {count}")
cases.write_text(new)
charging = root / "vendor/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/DisjointReuse/SparseCharging.lean"
source = charging.read_text()
old = "induction j using Nat.strong_induction_on with\n  | h j ih =>"
new = "induction j using Nat.strong_induction_on with\n  | ind j ih =>"
if source.count(old) != 1:
    raise RuntimeError("Unexpected SparseCharging.lean induction site")
charging.write_text(source.replace(old, new))
print("Applied staged TM.code qualification and strong-induction case rename.")
