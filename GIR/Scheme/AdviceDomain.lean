import GIR.Scheme.Validity

/-! Finite Cartesian advice domain facts. -/
namespace GIR.Scheme

theorem adviceVectors_width (ds : List (List Int)) (eta : List Int)
    (h : eta ∈ adviceVectors ds) : eta.length = ds.length :=
  GIR.cartesianWords_length ds eta h

#print axioms adviceVectors_width

end GIR.Scheme
