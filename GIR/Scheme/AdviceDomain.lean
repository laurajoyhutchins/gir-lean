import GIR.Scheme.Validity

open GIR.Algebra

/-! Finite Cartesian advice domain facts. -/
namespace GIR.Counting

theorem adviceVectors_width (ds : List (List Int)) (eta : List Int)
    (h : eta ∈ adviceVectors ds) : eta.length = ds.length := by
  induction ds generalizing eta with
  | nil =>
    have he : eta = [] := by simpa [adviceVectors] using h
    simp [he]
  | cons dom rest ih =>
    unfold adviceVectors at h
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hv
    simp [ih tail ht]

#print axioms adviceVectors_width

end GIR.Counting
