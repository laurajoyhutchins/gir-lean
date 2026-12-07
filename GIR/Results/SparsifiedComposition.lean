import GIR.SAT.Sparsification.ReachableWidth
import GIR.SAT.Sparsification.CanonicalSerialization
import GIR.Results.SparsifiedCount

/-! Compose the existing disjoint traversal and scheduled geographic leaf. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Sparsification.Traversal GIR.Sparsification.Totality

variable {n : Nat}

/-- Serialize a typed terminal and use the already implemented reduced
scheduled counter. No SAT.count call appears in the executable path. -/
def scheduledSetLeaf (a b g : Nat) (F : SAT.CNF (Fin n)) : Option Nat :=
  GIR.Reduction.scheduledOccurrenceRun a b g n (toGIR (canonicalRaw F))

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
    CompleteAtWidth (n := n) M 3 (terminalRun (scheduledSetLeaf a b g)) := by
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

#print axioms scheduledSparseRun_complete

end GIR.Sparsification
