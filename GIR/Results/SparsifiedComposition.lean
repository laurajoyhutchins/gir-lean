import GIR.SAT.Sparsification.ReachableWidth
import GIR.SAT.Sparsification.CanonicalSerialization
import GIR.Results.SparsifiedCount

/-! Compose the existing disjoint traversal and scheduled geographic leaf. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality

variable {n : Nat}

/-- Serialize a typed terminal and use the already implemented reduced
scheduled counter. No OAI.Algorithms.SubexponentialSAT.SAT.count call appears in the executable path. -/
def countCanonicalSparsificationLeaf (a b g : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Option Nat :=
  GIR.SAT.Occurrence.countWithOccurrenceReduction a b g n (toGIR (canonicalRaw F))

/-- The same scheduled leaf is used at every node. The controller retains
the original ambient variable universe and restores unused multiplicity
inside each occurrence-reduced terminal service. -/
def countWithSparsification (M a b g : Nat) (F : RawCNF n) : Option Nat :=
  countAutoRun M (countCanonicalSparsificationLeaf a b g) (ExecCNF.formulaSet F)

/-- The pending leaf theorem is stated over the actual reduced formula,
not a guessed count, and is consumed only for the original width. -/
theorem countCanonicalSparsificationLeaf_complete_at_width (M a b g : Nat)
    (h : ∀ F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
      F ≠ ∅ → 0 < n → SparsePriority.select F M = none →
      countSparsificationLeaf a b g (canonicalRaw F) = some (rawCount (canonicalRaw F))) :
    CompleteAtWidth (n := n) M 3 (terminalRun (countCanonicalSparsificationLeaf a b g)) := by
  apply terminalRun_complete_at_width
  intro F hw he hn ht
  unfold countCanonicalSparsificationLeaf
  rw [← canonicalRaw_count F]
  exact h F hw he hn ht

theorem countWithSparsification_complete (M a b g : Nat) (hM : 2 ≤ M)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (h : ∀ G : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 G →
      G ≠ ∅ → 0 < n → SparsePriority.select G M = none →
      countSparsificationLeaf a b g (canonicalRaw G) = some (rawCount (canonicalRaw G))) :
    countWithSparsification M a b g F = some (rawCount F) := by
  unfold countWithSparsification rawCount
  apply countAutoRun_complete_at_width M 3 hM
  · intro G hg he hn ht
    unfold countCanonicalSparsificationLeaf
    rw [← canonicalRaw_count G]
    exact h G hg he hn ht
  · exact formulaSet_width_le F hw

#print axioms countWithSparsification_complete

end GIR.SAT.Sparsification
