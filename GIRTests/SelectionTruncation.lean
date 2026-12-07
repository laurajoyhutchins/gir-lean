import GIR.Counting.SelectionTruncation

namespace GIRTests
open GIR.Counting GIR.RobustRetrieval

/-- Two identical incidence entries deliberately exercise occurrence multiplicity. -/
private def repeatScheme : Scheme Nat Unit where
  width := 2
  colors := 2
  variables := [[1,0]]
  predicates := [[0,0]]
  incidences := [0,0]
  edge := fun _ => (0,0)
  positive := fun _ => true
  terms := fun _ => [{varId := 0, coefficient := 1, degree := [1,0]}]
  adviceConstant := fun _ _ => 0
  domains := []
  unpack := fun _ => ()
  localChecks := fun _ _ _ _ _ => true
  advice := fun _ => ()

-- The full coefficient really exists and is negative; exclusion is not cancellation.
example : product 2 ((List.range 2).map fun c =>
    schemeClusterSum repeatScheme () () 0 c [(0,true),(0,true)]) = [([2,0],-1)] := by decide
example : schemeContract repeatScheme () () 0 1 [true,true] = 0 := by decide
example : schemeContract repeatScheme () () 0 2 [true,true] = -1 := by decide
example : schemeContract repeatScheme () () 0 1 [true,false] = 1 := by decide
example : foldMasks (fun m acc => acc + schemeContract repeatScheme () () 0 1 m) 2 1 [] (-4) =
    -4 + ((words 2).map (schemeContract repeatScheme () () 0 1)).sum := by decide
example : lowMasks 3 0 = (words 3).filter (fun w => weight w ≤ 0) := by decide
example : lowMasks 3 4 = (words 3).filter (fun w => weight w ≤ 4) := by decide

end GIRTests
