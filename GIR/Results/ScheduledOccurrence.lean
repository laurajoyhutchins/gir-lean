import GIR.Results.BoundedOccurrence
import GIR.Counting.Scheduled

/-! Composition of the actual scheduled geographic engine with the
occurrence-copy reduction. This module consumes the native exact
multiplicity and graph-admission theorems. It requires no sparsifier
representation or vendored dependency. -/

namespace GIR.Reduction

open GIR.Counting

/-- Execute the scheduled geographic counter on the occurrence-reduced
formula, retaining refusal and restoring the unused-variable multiplicity.
The reduction and scheduled computation are the existing implementations. -/
def scheduledOccurrenceRun (a b g n : Nat) (f : GIR.CNF.Formula) : Option Nat := do
  if !validInput n f then none else
  let r := reduce n f
  let c ← scheduledRun a b g r.n r.formula
  pure (2^r.unused * c)

/-- The remaining premise concerns exactly the admitted reduced formula,
not an arbitrary formula of the original width. -/
theorem scheduledOccurrenceRun_complete (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : scheduledRun a b g (reduce n f).n (reduce n f).formula =
      some (oracle (reduce n f).n (reduce n f).formula)) :
    scheduledOccurrenceRun a b g n f = some (oracle n f) := by
  rw [occurrence_oracle_count_preserving n f hv]
  simp [scheduledOccurrenceRun, hv, hc]

/-- An exact scheduled counter on the admitted graph domain implies the
exact scheduled occurrence-reduced counter on all valid width-three CNFs.
No multiplicity or graph-admission premise remains. -/
theorem scheduledOccurrenceRun_complete_of_graph (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : ∀ (m : Nat) (q : GIR.CNF.Formula),
      GIR.Geography.validGraph m (q.map (List.map Prod.fst)) = true →
      scheduledRun a b g m q = some (oracle m q)) :
    scheduledOccurrenceRun a b g n f = some (oracle n f) :=
  scheduledOccurrenceRun_complete a b g n f hv
    (hc (reduce n f).n (reduce n f).formula (reduce_validGraph n f hv))

/-- Refusal is preserved rather than replaced by an arbitrary count. -/
theorem scheduledOccurrenceRun_refuses (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = false) :
    scheduledOccurrenceRun a b g n f = none := by
  simp [scheduledOccurrenceRun, hv]

theorem scheduledOccurrenceRun_leaf_refuses (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : scheduledRun a b g (reduce n f).n (reduce n f).formula = none) :
    scheduledOccurrenceRun a b g n f = none := by
  simp [scheduledOccurrenceRun, hv, hc]

#print axioms scheduledOccurrenceRun_complete
#print axioms scheduledOccurrenceRun_complete_of_graph
#print axioms scheduledOccurrenceRun_refuses
#print axioms scheduledOccurrenceRun_leaf_refuses

end GIR.Reduction
