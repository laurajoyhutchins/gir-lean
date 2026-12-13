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

def replace_once(path, old, new):
    file = root / path
    source = file.read_text()
    if source.count(old) != 1:
        raise RuntimeError(f"Unexpected compatibility site: {path}")
    file.write_text(source.replace(old, new))

replace_once(
    "GIR/Complexity/Composition/PolyTDFSDerivation.lean",
    "induction r using Nat.strong_induction_on generalizing f F with\n  | h r ih =>",
    "induction r using Nat.strong_induction_on generalizing f F with\n  | ind r ih =>",
)
# Explicitly compose the certified equality and conjunction instead of
# triggering the new fun_prop's decide elaboration on the branch.
replace_once(
    "vendor/anthropic/ToTuring/Lib/List1b.lean",
    "(f := fun p c r => (p.1.1 && decide (p.2 = c), r)) (by fun_prop) (by fun_prop) (by fun_prop)).congr",
    """(f := fun p c r => (p.1.1 && decide (p.2 = c), r)) (by fun_prop) (by fun_prop)
      (prodMk (and' (by fun_prop) (Groundwork.PolyT.decide_eq (by fun_prop) (by fun_prop)))
        (by fun_prop))).congr""",
)
print("Applied list equality proof and DFS induction compatibility fixes.")

# The root vendor snapshot stays immutable. Adapt its equality proof only in the overlay.
replace_once(
    "vendor/anthropic/ToTuring/Lib/Nat1.lean",
    "  have h : PolyT (fun p : ℕ × ℕ => decide (Nat.bits p.1 = Nat.bits p.2)) := by fun_prop",
    "  have h : PolyT (fun p : ℕ × ℕ => decide (Nat.bits p.1 = Nat.bits p.2)) :=\n    decide_eq (bits (fst id')) (bits (snd id'))",
)

# Binary arithmetic API compatibility (staged copy only).
nat1b = root / "vendor/anthropic/ToTuring/Lib/Nat1b.lean"
replace_once(
    str(nat1b.relative_to(root)),
    "public import ToTuring.Lib.Nat1\n",
    "public import ToTuring.Lib.Nat1\nimport Mathlib.Data.Nat.Bitwise\n",
)
replace_once(
    str(nat1b.relative_to(root)),
    "(countP (f := fun x e => decide (e = b x)) (by fun_prop) hl).congr",
    "(countP (f := fun x e => decide (e = b x)) (decide_eq (snd id') (comp hb (fst id'))) hl).congr",
)
replace_once(
    str(nat1b.relative_to(root)),
    "refine foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (by fun_prop) (by fun_prop)",
    """refine foldr (g := fun x e c => if e = b x then 0 else c + 1) hl (const 0)
      (ite' (decide_eq (fst (snd id')) (comp hb (fst id'))) (const 0)
        (add (snd (snd id')) (const 1)))""",
)

# Explicit equality composition for staged list membership.
replace_once(
    "vendor/anthropic/ToTuring/Lib/List3.lean",
    "  have h : PolyT (fun x => (l x).any fun e => decide (b x = e)) := by fun_prop",
    """  have h : PolyT (fun x => (l x).any fun e => decide (b x = e)) :=
    any (f := fun x e => decide (b x = e)) (decide_eq (comp hb (fst id')) (snd id')) hl""",
)

# Reuse explicit arithmetic and equality composition from the Lean 4.36 port.
replace_once(
    "GIR/Complexity/Polynomial/PolyTDensePair.lean",
    "    fun_prop\n  exact (PolyT.map hbody hr)",
    "    apply PolyT.ite'\n    · exact PolyT.decide_eq (PolyT.fst (PolyT.fst PolyT.id'))\n        (PolyT.comp (f := some) (by fun_prop) (PolyT.snd PolyT.id'))\n    · fun_prop\n    · fun_prop\n  exact (PolyT.map hbody hr)",
)
replace_once(
    "GIR/Complexity/Composition/ETHInput.lean",
    "/-- Reading the list of clauses",
    "set_option maxHeartbeats 2000000 in\n/-- Reading the list of clauses",
)
replace_once(
    "GIR/Complexity/Composition/ETHInput.lean",
    "PolyT.take (by fun_prop) hr",
    "PolyT.take (PolyT.div (PolyT.length hb) (PolyT.mul (PolyT.const 3) hw)) hr",
)
