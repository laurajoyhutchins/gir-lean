import GIR.SAT.Sparsification.Density
import OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify

/-! Canonical syntax transport. Only the upstream deterministic serializer is
used; the ordinary decision sparsifier is not executed. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

abbrev canonicalRaw (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : RawCNF n :=
  ExecQuantitativeSparsify.formulaList F

theorem canonicalRaw_set (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    ExecCNF.formulaSet (canonicalRaw F) = F :=
  ExecQuantitativeSparsify.formulaList_set F

theorem canonicalRaw_count (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    rawCount (canonicalRaw F) = OAI.Algorithms.SubexponentialSAT.SAT.count F := by
  unfold rawCount
  rw [canonicalRaw_set]

theorem canonicalRaw_width (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) (k : Nat)
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost k F) :
    ∀ C ∈ canonicalRaw F, C.length ≤ k :=
  ExecQuantitativeSparsify.formulaList_width F k hw

theorem canonicalRaw_literal_nodup (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    ∀ C ∈ canonicalRaw F, C.Nodup := by
  intro C hC
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  simp [ExecQuantitativeSparsify.literalList]

theorem canonicalRaw_clause_nodup (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    ((canonicalRaw F).map ExecCNF.clauseSet).Nodup := by
  have he : (canonicalRaw F).map ExecCNF.clauseSet =
      ExecQuantitativeSparsify.orderedClauses F := by
    simp [ExecQuantitativeSparsify.formulaList, List.map_map, Function.comp_def]
  rw [he]
  simp [ExecQuantitativeSparsify.orderedClauses]

/-- The GIR input guard succeeds for typed width-three syntax.
Every literal is in the original declared ambient variable range. -/
theorem toGIR_validInput (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    GIR.SAT.Occurrence.validInput n (toGIR F) = true := by
  unfold GIR.SAT.Occurrence.validInput
  apply List.all_eq_true.mpr
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  rw [Bool.and_eq_true]
  constructor
  · simpa only [List.length_map, decide_eq_true_eq] using hw D hD
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    simpa only [decide_eq_true_eq] using v.variable.isLt

theorem canonicalRaw_validInput (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n))
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F) :
    GIR.SAT.Occurrence.validInput n (toGIR (canonicalRaw F)) = true :=
  toGIR_validInput _ (canonicalRaw_width F 3 hw)

/-- Discharge all raw-list side conditions in the recovered density result. -/
theorem canonical_terminal_reduction_size (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) (M : Nat)
    (hM : 2 ≤ M) (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F)
    (ht : SparsePriority.select F M = none) :
    (GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))).n ≤ 4 * M ^ 2 * n := by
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

end GIR.SAT.Sparsification
