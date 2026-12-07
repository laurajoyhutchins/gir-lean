import GIR.SAT.Sparsification.ReachableWidth
import GIR.SAT.Sparsification.Density
import GIR.Results.SparsifiedCount
import OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify

/-! Canonical serialization of the actual disjoint DFS terminal formulas.

Only the serialization functions of ExecQuantitativeSparsify are reused here.
Its ordinary decision sparsification algorithm is NOT used for counting.
The disjoint selector and traversal are unchanged. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Sparsification.Traversal GIR.Sparsification.Totality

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

/-- Serialize a typed terminal and use the already implemented reduced
scheduled counter. No SAT.count call appears in the executable path. -/
def scheduledSetLeaf (a b g : Nat) (F : SAT.CNF (Fin n)) : Option Nat :=
  scheduledLeaf a b g (canonicalRaw F)

/-- The same scheduled leaf is used at every node. The controller retains
the original ambient variable universe and restores unused multiplicity
inside each occurrence-reduced terminal service. -/
def scheduledSparseRun (M a b g : Nat) (F : RawCNF n) : Option Nat :=
  countAutoRun M (scheduledSetLeaf a b g) (ExecCNF.formulaSet F)

/-- The pending leaf theorem is stated over the actual reduced formula,
not a guessed count, and is consumed only for the original width. -/
theorem scheduledSetLeaf_complete_at_width (M a b g : Nat)
    (h : ∀ F : SAT.CNF (Fin n), SAT.WidthAtMost 3 F →
      F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      scheduledLeaf a b g (canonicalRaw F) = some (rawCount (canonicalRaw F))) :
    CompleteAtWidth M 3 (terminalRun (scheduledSetLeaf a b g)) := by
  apply terminalRun_complete_at_width
  intro F hw he hn ht
  unfold scheduledSetLeaf
  rw [← canonicalRaw_count F]
  exact h F hw he hn ht

theorem scheduledSparseRun_complete (M a b g : Nat) (hM : 2 ≤ M)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (h : ∀ G : SAT.CNF (Fin n), SAT.WidthAtMost 3 G →
      G ≠ ∅ → 0 < n → SparsePriority.select G M = none →
      scheduledLeaf a b g (canonicalRaw G) = some (rawCount (canonicalRaw G))) :
    scheduledSparseRun M a b g F = some (rawCount F) := by
  unfold scheduledSparseRun rawCount
  apply countAutoRun_complete_at_width M 3 hM
  · intro G hg he hn ht
    unfold scheduledSetLeaf
    rw [← canonicalRaw_count G]
    exact h G hg he hn ht
  · exact formulaSet_width_le F hw

#print axioms canonicalRaw_set
#print axioms canonicalRaw_count
#print axioms canonicalRaw_width
#print axioms canonicalRaw_literal_nodup
#print axioms canonicalRaw_clause_nodup
#print axioms toGIR_validInput
#print axioms canonical_terminal_reduction_size
#print axioms scheduledSparseRun_complete

end GIR.Sparsification
