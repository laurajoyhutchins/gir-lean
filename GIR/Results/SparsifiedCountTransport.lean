import GIR.Results.SparsifiedComposition
import GIR.SAT.Sparsification.CountTransport

/-! Composition at the reference-count boundary.

The native occurrence reduction supplies exact multiplicity and graph
admission. Only correctness of the actual scheduled geographic engine
on the admitted graph domain remains (milestone #11).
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
leaf. The native occurrence theorem supplies unused-variable multiplicity. -/
theorem scheduledLeaf_complete_of_reduced_count (a b g : Nat)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hc : GIR.Counting.scheduledRun a b g
      (GIR.Reduction.reduce n (toGIR F)).n
      (GIR.Reduction.reduce n (toGIR F)).formula =
      some (GIR.Counting.oracle (GIR.Reduction.reduce n (toGIR F)).n
        (GIR.Reduction.reduce n (toGIR F)).formula)) :
    scheduledLeaf a b g F = some (rawCount F) := by
  rw [rawCount_eq_listModelCount, listModelCount_eq_oracle]
  exact GIR.Reduction.scheduledOccurrenceRun_complete a b g n (toGIR F)
    (toGIR_validInput F hw) hc

/-- The native admission theorem discharges the graph guard on every
width-three typed terminal. Only the actual geographic count is assumed. -/
theorem scheduledLeaf_complete_of_graph (a b g : Nat)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hc : ∀ (m : Nat) (q : GIR.Counting.Formula),
      GIR.Embedding.validGraph m (q.map (List.map Prod.fst)) = true →
      GIR.Counting.scheduledRun a b g m q = some (GIR.Counting.oracle m q)) :
    scheduledLeaf a b g F = some (rawCount F) := by
  rw [rawCount_eq_listModelCount, listModelCount_eq_oracle]
  exact GIR.Reduction.scheduledOccurrenceRun_complete_of_graph a b g n (toGIR F)
    (toGIR_validInput F hw) hc

/-- The actual disjoint DFS requires only successful exact scheduled
counts of its reduced, nontrivial terminal formulas. -/
theorem scheduledSparseRun_complete_of_reduced_counts (M a b g : Nat)
    (hM : 2 ≤ M) (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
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
    (canonicalRaw_width G 3 hg) (hc G hg he hn ht)

/-- Functional sparsification closure. The sole algorithmic premise is
the #11 scheduled geographic correctness theorem on admitted graphs.
Occurrence multiplicity, admission, canonical transport and disjoint
traversal are supplied by named native theorems. -/
theorem scheduledSparseRun_complete_of_graph (M a b g : Nat)
    (hM : 2 ≤ M) (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hc : ∀ (m : Nat) (q : GIR.Counting.Formula),
      GIR.Embedding.validGraph m (q.map (List.map Prod.fst)) = true →
      GIR.Counting.scheduledRun a b g m q = some (GIR.Counting.oracle m q)) :
    scheduledSparseRun M a b g F = some (rawCount F) := by
  apply scheduledSparseRun_complete M a b g hM F hw
  intro G hg _ _ _
  exact scheduledLeaf_complete_of_graph a b g (canonicalRaw G)
    (canonicalRaw_width G 3 hg) hc

#print axioms listModelCount_eq_oracle
#print axioms scheduledLeaf_complete_of_reduced_count
#print axioms scheduledLeaf_complete_of_graph
#print axioms scheduledSparseRun_complete_of_reduced_counts
#print axioms scheduledSparseRun_complete_of_graph

end GIR.Sparsification
