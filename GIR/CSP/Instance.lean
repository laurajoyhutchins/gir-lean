import Lean

/-! Finite CNF representation, independent of retrieval and counting. -/
namespace GIR.Counting

abbrev Literal := Nat × Bool
abbrev Formula := List (List Literal)

end GIR.Counting
