import GIR.Results.BoundedOccurrence
import GIR.Counting.Scheduled

/-! Composition of the actual scheduled geographic engine with the
occurrence-copy reduction. This module consumes the native exact
multiplicity and graph-admission theorems. It requires no sparsifier
representation or vendored dependency. -/

namespace GIR.SAT.Occurrence

open GIR.Counting

/-- Execute the scheduled geographic counter on the occurrence-reduced
formula, retaining refusal and restoring the unused-variable multiplicity.
The reduction and scheduled computation are the existing implementations. -/
def countWithOccurrenceReduction (a b g n : Nat) (f : GIR.CNF.Formula) : Option Nat := do
  if !validInput n f then none else
  let r := reduce n f
  let c ← countGeographicScheduled a b g r.n r.formula
  pure (2^r.unused * c)

/-- The remaining premise concerns exactly the admitted reduced formula,
not an arbitrary formula of the original width. -/
theorem countWithOccurrenceReduction_eq_some_modelCount_of_reducedCount (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : countGeographicScheduled a b g (reduce n f).n (reduce n f).formula =
      some (GIR.CNF.modelCount (reduce n f).n (reduce n f).formula)) :
    countWithOccurrenceReduction a b g n f = some (GIR.CNF.modelCount n f) := by
  rw [modelCount_eq_unusedFactor_mul_reducedModelCount n f hv]
  simp [countWithOccurrenceReduction, hv, hc]

/-- An exact scheduled counter on the admitted graph domain implies the
exact scheduled occurrence-reduced counter on all valid width-three CNFs.
No multiplicity or graph-admission premise remains. -/
theorem countWithOccurrenceReduction_eq_some_modelCount_of_graphCount (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : ∀ (m : Nat) (q : GIR.CNF.Formula),
      GIR.Geography.validGraph m (q.map (List.map Prod.fst)) = true →
      countGeographicScheduled a b g m q = some (GIR.CNF.modelCount m q)) :
    countWithOccurrenceReduction a b g n f = some (GIR.CNF.modelCount n f) :=
  countWithOccurrenceReduction_eq_some_modelCount_of_reducedCount a b g n f hv
    (hc (reduce n f).n (reduce n f).formula (reduce_validGraph n f hv))

/-- Refusal is preserved rather than replaced by an arbitrary count. -/
theorem countWithOccurrenceReduction_eq_none_of_invalidInput (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = false) :
    countWithOccurrenceReduction a b g n f = none := by
  simp [countWithOccurrenceReduction, hv]

theorem countWithOccurrenceReduction_eq_none_of_leafRefusal (a b g n : Nat) (f : GIR.CNF.Formula)
    (hv : validInput n f = true)
    (hc : countGeographicScheduled a b g (reduce n f).n (reduce n f).formula = none) :
    countWithOccurrenceReduction a b g n f = none := by
  simp [countWithOccurrenceReduction, hv, hc]

#print axioms countWithOccurrenceReduction_eq_some_modelCount_of_reducedCount
#print axioms countWithOccurrenceReduction_eq_some_modelCount_of_graphCount
#print axioms countWithOccurrenceReduction_eq_none_of_invalidInput
#print axioms countWithOccurrenceReduction_eq_none_of_leafRefusal

end GIR.SAT.Occurrence
