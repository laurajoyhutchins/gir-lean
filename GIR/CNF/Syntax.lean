import Lean

/-! Finite CNF representation, independent of retrieval and counting. -/
namespace GIR.CNF

abbrev Literal := Nat × Bool
abbrev Formula := List (List Literal)

end GIR.CNF
