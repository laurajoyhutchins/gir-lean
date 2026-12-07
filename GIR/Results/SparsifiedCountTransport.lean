import GIR.Results.SparsifiedComposition
import GIR.SAT.Sparsification.CountTransport

/-! Composition at the reference-count boundary.

The occurrence theorem in the occurrence-reduction milestone identifies
the two finite model counts with free-variable multiplicity. The exact
scheduled counting milestone must supply the remaining actual leaf result.
Neither reference enumerator is invoked by scheduledSparseRun. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- The testing oracle and the reduction-side finite word count have the
same semantics, including the ordering and multiplicity of words. -/
theorem listModelCount_eq_oracle (n : Nat) (f : GIR.Counting.Formula) :
    listModelCount n f = GIR.Counting.oracle n f := by
  have hrow (w : List Bool) (r : List GIR.Counting.Literal) :
      r.any (fun l => w[l.1]! == l.2) =
        r.any (fun (j,b) => w[j]! == b) := by
    induction r with
    | nil => rfl
    | cons l r ih =>
      rcases l with ⟨j,b⟩
      simp only [List.any_cons, ih]
  have h (w : List Bool) : evalList (fun j => w[j]!) f =
      f.all (fun row => row.any fun (j,b) => w[j]! == b) := by
    unfold evalList
    induction f with
    | nil => rfl
    | cons r f ih =>
      simp only [List.all_cons, hrow, ih]
  simp only [listModelCount, GIR.Counting.oracle, h]

/-- A successful exact reduced count is lifted by the actual executable
leaf, with all ambient-variable multiplicity restored. -/
theorem scheduledLeaf_complete_of_reduced_count (a b g : Nat)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hm : listModelCount n (toGIR F) =
      2 ^ (GIR.Reduction.reduce n (toGIR F)).unused *
        listModelCount (GIR.Reduction.reduce n (toGIR F)).n
          (GIR.Reduction.reduce n (toGIR F)).formula)
    (hc : GIR.Counting.scheduledRun a b g
      (GIR.Reduction.reduce n (toGIR F)).n
      (GIR.Reduction.reduce n (toGIR F)).formula =
      some (GIR.Counting.oracle (GIR.Reduction.reduce n (toGIR F)).n
        (GIR.Reduction.reduce n (toGIR F)).formula)) :
    scheduledLeaf a b g F = some (rawCount F) := by
  have hv := toGIR_validInput F hw
  rw [rawCount_eq_listModelCount, hm, listModelCount_eq_oracle]
  simp [scheduledLeaf, hv, hc]

/-- Compose the actual disjoint DFS with exact counting of its reduced
terminal formulas. The two premises are intentionally separate so the
occurrence-copy theorem and scheduled geographic theorem can discharge
them independently when their milestone branches join. -/
theorem scheduledSparseRun_complete_of_reduced_counts (M a b g : Nat)
    (hM : 2 ≤ M) (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hm : ∀ G : SAT.CNF (Fin n), SAT.WidthAtMost 3 G →
      G ≠ ∅ → 0 < n → SparsePriority.select G M = none →
      listModelCount n (toGIR (canonicalRaw G)) =
        2 ^ (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).unused *
          listModelCount (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).n
            (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).formula)
    (hc : ∀ G : SAT.CNF (Fin n), SAT.WidthAtMost 3 G →
      G ≠ ∅ → 0 < n → SparsePriority.select G M = none →
      GIR.Counting.scheduledRun a b g
        (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).n
        (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).formula =
        some (GIR.Counting.oracle
          (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).n
          (GIR.Reduction.reduce n (toGIR (canonicalRaw G))).formula)) :
    scheduledSparseRun M a b g F = some (rawCount F) := by
  apply scheduledSparseRun_complete M a b g hM F hw
  intro G hg he hn ht
  exact scheduledLeaf_complete_of_reduced_count a b g (canonicalRaw G)
    (canonicalRaw_width G 3 hg) (hm G hg he hn ht) (hc G hg he hn ht)

#print axioms listModelCount_eq_oracle
#print axioms scheduledLeaf_complete_of_reduced_count
#print axioms scheduledSparseRun_complete_of_reduced_counts

end GIR.Sparsification
