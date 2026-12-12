import GIR.Results.SparsifiedCountTransport
import GIR.Results.ExactLeaf

/-! Exact geographic leaf and canonical terminal admission, independent of the retired traversal. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- Exact raw leaf count on width-three input, including the declared
ambient variables not used by the formula. -/
theorem countSparsificationLeaf_eq_some_rawCount (a b g : Nat) (F : RawCNF n)
    (hw : ∀ C ∈ F, C.length ≤ 3)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    countSparsificationLeaf a b g F = some (rawCount F) :=
  countSparsificationLeaf_eq_some_rawCount_of_graphCount a b g F hw
    (fun m q hq => GIR.Counting.countGeographicScheduled_eq_some_modelCount a b g m q ha hab hg hq)

/-- Actual canonical terminal formulas reduce to admitted bounded-degree
instances of the explicit size bound, with the precise unused multiplier. -/
theorem canonical_terminal_reduction_correct_and_bounded (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) (M : Nat)
    (hM : 2 ≤ M) (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F)
    (ht : SparsePriority.select F M = none) :
    let r := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
    r.n ≤ 4 * M ^ 2 * n ∧
    GIR.Geography.validGraph r.n (r.formula.map (List.map Prod.fst)) = true ∧
    rawCount (canonicalRaw F) =
      2 ^ r.unused * GIR.CNF.modelCount r.n r.formula := by
  dsimp only
  refine ⟨canonical_terminal_reduction_size F M hM hw ht,
    GIR.SAT.Occurrence.reduce_validGraph n (toGIR (canonicalRaw F))
      (canonicalRaw_validInput F hw), ?_⟩
  rw [rawCount_eq_listModelCount, listModelCount_eq_modelCount]
  exact GIR.SAT.Occurrence.modelCount_eq_unusedFactor_mul_reducedModelCount n (toGIR (canonicalRaw F))
    (canonicalRaw_validInput F hw)

#print axioms countSparsificationLeaf_eq_some_rawCount
#print axioms canonical_terminal_reduction_correct_and_bounded

end GIR.SAT.Sparsification
