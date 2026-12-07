import GIR.Algebra.Polynomial

/-! Ownership is an indexed first-match scan. Splitting at the requested
axis requires no precomputed ownership flag. The inclusive boundary is
part of the specification. -/
namespace GIR.Complexity
open GIR.Counting

def ownerScan (cap axis : Nat) (e : Exponent) : Bool :=
  !(e.take axis).any (fun d => d ≤ cap) &&
    (e[axis]?.any (fun d => d ≤ cap))

theorem owner_eq_findIdx (cap : Nat) (e : Exponent) :
    owner cap e = e.findIdx? (fun d => d ≤ cap) := by
  simpa [owner] using (List.findIdx?_eq_fst_find?_zipIdx (xs := e) (p := fun d => decide (d ≤ cap))).symm

theorem ownerScan_correct (cap axis : Nat) (e : Exponent) :
    ownerScan cap axis e = true ↔ owner cap e = some axis := by
  rw [owner_eq_findIdx]
  unfold ownerScan
  induction e generalizing axis with
  | nil => simp
  | cons d ds ih =>
    cases axis with
    | zero => simp [List.findIdx?_cons]
    | succ axis =>
      simp only [List.take_succ_cons,List.any_cons,List.getElem?_cons_succ,List.findIdx?_cons]
      by_cases h : d ≤ cap
      · simp [h]
      · simp [h, ← ih]

theorem ownerScan_beq (cap axis : Nat) (e : Exponent) :
    ownerScan cap axis e = (owner cap e == some axis) := by
  apply Bool.eq_iff_iff.mpr
  rw [ownerScan_correct,beq_iff_eq]

example : ownerScan 2 1 [3,2,0] = true := by decide
example : ownerScan 2 2 [3,2,0] = false := by decide
example : ownerScan 0 2 [1,1] = false := by decide
example : ownerScan 0 0 [] = false := by decide

#print axioms owner_eq_findIdx
#print axioms ownerScan_correct
#print axioms ownerScan_beq
end GIR.Complexity
