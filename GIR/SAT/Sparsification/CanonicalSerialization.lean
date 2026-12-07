import GIR.SAT.Sparsification.Density
import OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify

/-! Canonical syntax transport. Only the upstream deterministic serializer is
used; the ordinary decision sparsifier is not executed. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

abbrev canonicalRaw (F : SAT.CNF (Fin n)) : RawCNF n :=
  ExecQuantitativeSparsify.formulaList F

theorem canonicalRaw_set (F : SAT.CNF (Fin n)) :
    ExecCNF.formulaSet (canonicalRaw F) = F :=
  ExecQuantitativeSparsify.formulaList_set F

theorem canonicalRaw_count (F : SAT.CNF (Fin n)) :
    rawCount (canonicalRaw F) = SAT.count F := by
  unfold rawCount
  rw [canonicalRaw_set]

theorem canonicalRaw_width (F : SAT.CNF (Fin n)) (k : Nat)
    (hw : SAT.WidthAtMost k F) :
    ∀ C ∈ canonicalRaw F, C.length ≤ k :=
  ExecQuantitativeSparsify.formulaList_width F k hw

theorem canonicalRaw_literal_nodup (F : SAT.CNF (Fin n)) :
    ∀ C ∈ canonicalRaw F, C.Nodup := by
  intro C hC
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  unfold ExecQuantitativeSparsify.literalList
  exact Finset.sort_nodup _ _

theorem canonicalRaw_clause_nodup (F : SAT.CNF (Fin n)) :
    ((canonicalRaw F).map ExecCNF.clauseSet).Nodup := by
  have he : (canonicalRaw F).map ExecCNF.clauseSet =
      ExecQuantitativeSparsify.orderedClauses F := by
    simp [ExecQuantitativeSparsify.formulaList, List.map_map, Function.comp_def]
  rw [he]
  unfold ExecQuantitativeSparsify.orderedClauses
  exact Finset.sort_nodup _ _

/-- The GIR input guard succeeds for typed width-three syntax.
Every literal is in the original declared ambient variable range. -/
theorem toGIR_validInput (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    GIR.Reduction.validInput n (toGIR F) = true := by
  unfold GIR.Reduction.validInput
  apply List.all_eq_true.mpr
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  apply Bool.and_eq_true.mpr
  constructor
  · simpa only [List.length_map, decide_eq_true_eq] using hw D hD
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    simpa only [decide_eq_true_eq] using v.variable.isLt

theorem canonicalRaw_validInput (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost 3 F) :
    GIR.Reduction.validInput n (toGIR (canonicalRaw F)) = true :=
  toGIR_validInput _ (canonicalRaw_width F 3 hw)

/-- Discharge all raw-list side conditions in the recovered density result. -/
theorem canonical_terminal_reduction_size (F : SAT.CNF (Fin n)) (M : Nat)
    (hM : 2 ≤ M) (hw : SAT.WidthAtMost 3 F)
    (ht : SparsePriority.select F M = none) :
    (GIR.Reduction.reduce n (toGIR (canonicalRaw F))).n ≤ 4 * M ^ 2 * n := by
  apply reduction_size_le (canonicalRaw F) M hM
    (canonicalRaw_literal_nodup F) (canonicalRaw_clause_nodup F)
    (canonicalRaw_width F 3 hw)
  rwa [canonicalRaw_set]

#print axioms canonicalRaw_set
#print axioms canonicalRaw_count
#print axioms canonicalRaw_width
#print axioms canonicalRaw_literal_nodup
#print axioms canonicalRaw_clause_nodup
#print axioms toGIR_validInput
#print axioms canonical_terminal_reduction_size

end GIR.Sparsification
