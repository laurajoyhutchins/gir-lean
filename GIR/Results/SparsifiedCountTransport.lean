import GIR.Results.SparsifiedComposition
import GIR.SAT.Sparsification.CountTransport

/-! Composition at the reference-count boundary.

The occurrence theorem in the occurrence-reduction milestone identifies
the two finite model counts with free-variable multiplicity. The exact
scheduled counting milestone must supply the remaining actual leaf result.
These identities concern the mathematical leaf boundary, independently of traversal. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- The testing oracle and the reduction-side finite word count have the
same semantics, including the ordering and multiplicity of words. -/
theorem listModelCount_eq_oracle (n : Nat) (f : GIR.CNF.Formula) :
    listModelCount n f = GIR.Counting.oracle n f := by
  have hrow (w : List Bool) (r : List GIR.CNF.Literal) :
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

/-- The reference count crosses the typed/raw boundary; the native occurrence
composition discharges free-variable multiplicity and reduced graph admission. -/
theorem countSparsificationLeaf_complete_of_reduced_count (a b g : Nat)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hc : GIR.Counting.countGeographicScheduled a b g
      (GIR.SAT.Occurrence.reduce n (toGIR F)).n
      (GIR.SAT.Occurrence.reduce n (toGIR F)).formula =
      some (GIR.Counting.oracle (GIR.SAT.Occurrence.reduce n (toGIR F)).n
        (GIR.SAT.Occurrence.reduce n (toGIR F)).formula)) :
    countSparsificationLeaf a b g F = some (rawCount F) := by
  rw [rawCount_eq_listModelCount, listModelCount_eq_oracle]
  exact GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle_of_reducedCount a b g n (toGIR F)
    (toGIR_validInput F hw) hc

/-- The only remaining premise is exact scheduled counting on valid reduced
graphs, not occurrence multiplicity or graph admission. -/
theorem countSparsificationLeaf_complete_of_graph (a b g : Nat)
    (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hc : ∀ (m : Nat) (q : GIR.CNF.Formula),
      GIR.Geography.validGraph m (q.map (List.map Prod.fst)) = true →
      GIR.Counting.countGeographicScheduled a b g m q = some (GIR.Counting.oracle m q)) :
    countSparsificationLeaf a b g F = some (rawCount F) := by
  rw [rawCount_eq_listModelCount, listModelCount_eq_oracle]
  exact GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle_of_graphCount a b g n (toGIR F)
    (toGIR_validInput F hw) hc

#print axioms listModelCount_eq_oracle
#print axioms countSparsificationLeaf_complete_of_reduced_count
#print axioms countSparsificationLeaf_complete_of_graph

end GIR.SAT.Sparsification
