import GIR.SAT.Reduction

/-! Source-order numbering of literal positions, without normalization. -/
namespace GIR.Reduction
open GIR.Counting

/-- Shifting local indices gives exactly global indices. -/
private theorem numbered_row (row : List GIR.CNF.Literal) (i : Nat) :
    (row.zipIdx.map fun (l,j) => (i+j,l.2)) =
    ((row.zipIdx i).map fun (l,j) => (j,l.2)) := by
  have h := List.map_snd_add_zipIdx_eq_zipIdx (l := row) (n := i) (k := 0)
  rw [Nat.add_zero] at h
  rw [← h]
  simp [List.map_map, Function.comp_def, Nat.add_comm]

/-- The actual row numbering is the global source-order enumeration after
    flattening, with the literal sign unchanged. -/
theorem numberRows_flatten (f : GIR.CNF.Formula) (i : Nat) :
    (numberRows f i).flatten =
      (f.flatten.zipIdx i).map (fun (l,j) => (j,l.2)) := by
  induction f generalizing i with
  | nil => rfl
  | cons row rest ih =>
    simp only [numberRows, List.flatten_cons, List.zipIdx_append, List.map_append]
    rw [numbered_row, ih]

/-- Every index in the half-open interval occurs exactly once, in order. -/
theorem numberRows_indices (f : GIR.CNF.Formula) (i : Nat) :
    (numberRows f i).flatten.map Prod.fst = List.range' i f.flatten.length := by
  rw [numberRows_flatten, List.map_map]
  exact List.zipIdx_map_snd i f.flatten

/-- Each copy identifier appears once and only within the numbered interval. -/
theorem numberRows_bijective (f : GIR.CNF.Formula) (i : Nat) :
    ((numberRows f i).flatten.map Prod.fst).Nodup ∧
      ∀ j, j ∈ (numberRows f i).flatten.map Prod.fst ↔
        i ≤ j ∧ j < i + f.flatten.length := by
  rw [numberRows_indices]
  exact ⟨List.nodup_range', fun _ => List.mem_range'_1⟩

/-- The numbering preserves every clause width, including zero-width rows. -/
theorem numberRows_rowLengths (f : GIR.CNF.Formula) (i : Nat) :
    (numberRows f i).map List.length = f.map List.length := by
  induction f generalizing i with
  | nil => rfl
  | cons row rest ih => simp [numberRows, ih]

/-- The original variable and sign of the k-th literal are still associated
    with copy k+i. This is positional, so duplicate literals are distinct. -/
theorem numberRows_getElem (f : GIR.CNF.Formula) (i k : Nat) (h : k < f.flatten.length) :
    (numberRows f i).flatten[k]'(by rw [numberRows_flatten]; simpa using h) =
      (i+k, f.flatten[k].2) := by
  simp [numberRows_flatten, List.getElem_zipIdx]

/-- The reduced record's original-variable array is indexed by those same
    zero-based copy identifiers. -/
theorem reduce_originals_getElem (n : Nat) (f : GIR.CNF.Formula) (k : Nat)
    (h : k < f.flatten.length) :
    (reduce n f).originals[k]'(by simpa only [reduce, List.length_map] using h) = f.flatten[k].1 := by
  simp only [reduce, List.getElem_map]

#print axioms numberRows_flatten
#print axioms numberRows_indices
#print axioms numberRows_bijective
#print axioms numberRows_rowLengths
#print axioms numberRows_getElem
#print axioms reduce_originals_getElem
end GIR.Reduction
