import GIR.Counting.ModelCountEquality

open GIR.Scheme

open GIR.Algebra

/-! A deliberately non-first-owner end-to-end fixture, independent of
geographic construction. Both positive unit clauses use marker [1,0],
so the satisfying monomial [2,0] is owned only by axis one at cap one. -/
namespace GIRTests
open GIR.Counting GIR.RobustRetrieval MarkedExpansion ClusterEnumeration

private def twoUnitScheme : Scheme Nat Unit where
  width := 2
  colors := 2
  «variables» := [[0,0],[0,0]]
  predicates := [[1,0],[1,0]]
  incidences := [0,1]
  edge := fun i => (i,i)
  positive := fun _ => true
  terms := fun i => [{varId := i, coefficient := 1, degree := [1,0]}]
  adviceConstant := fun _ _ => 0
  domains := []
  unpack := fun _ => ()
  localChecks := fun _ _ _ _ _ => true
  advice := fun _ => ()

private def f : GIR.CNF.Formula := [[(0,true)],[(1,true)]]

example : owner 1 [2,0] = some 1 := by decide
example : countWithScheme twoUnitScheme 1 = 1 := by decide
example : countWithScheme twoUnitScheme 1 = (GIR.CNF.modelCount 2 f : Int) := by decide
example : GIR.CNF.modelCount 0 [] = 1 := by decide
example : GIR.CNF.modelCount 0 [[]] = 0 := by decide
example : GIR.CNF.modelCount 4 [[(0,true),(0,false)]] = 16 := by decide

end GIRTests
