import GIR.CNF.Semantics

/-! Standalone CNF semantics, with no dependency on retrieval or counting. -/
namespace GIRTests
open GIR.CNF

example : satisfiesCNF [] (fun _ => false) = true := by decide
example : satisfiesCNF [[]] (fun _ => true) = false := by decide
example : satisfiesCNF [[(0, true)], [(1, false)]] (fun j => j == 0) = true := by decide
example : modelCount 0 [] = 1 := by decide
example : modelCount 0 [[]] = 0 := by decide
example : modelCount 4 [] = 16 := by decide
example : modelCount 4 [[(0, true), (0, false)]] = 16 := by decide
example : modelCount 3 [[(1, true), (1, true)]] = 4 := by decide
example : modelCount 3 [[(1, true)], [(1, false)]] = 0 := by decide

end GIRTests
