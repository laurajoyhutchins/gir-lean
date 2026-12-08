import GIR.SAT.OccurrenceMultiplicity

namespace GIRTests.OccurrenceMultiplicity
open GIR.Counting GIR.SAT.Occurrence

private def countIdentity (n : Nat) (f : GIR.CNF.Formula) : Bool :=
  (models n f).length == 2^(reduce n f).unused * (models (reduce n f).n (reduce n f).formula).length

example : (models 0 []).length = 1 := by decide
example : (models 5 []).length = 32 := by decide
example : countIdentity 5 [] = true := by decide
example : countIdentity 5 [[]] = true := by decide
example : (models 5 [[]]).length = 0 := by decide
example : countIdentity 6 [[(2,true),(2,false),(2,true)],[(4,false)]] = true := by decide
example : (models 6 [[(2,true),(2,false),(2,true)],[(4,false)]]).length = 32 := by decide
example : countIdentity 5 [[(0,true)],[(0,false)]] = true := by decide
example : countIdentity 5 [[(3,true),(3,true)]] = true := by decide
example : freeVariables 6 [2,2,4] = [0,1,3,5] := by decide
example : countIdentity 8 [[(2,false),(7,true)],[(2,true),(4,true)],[(4,true)]] = true := by decide
example : (models 8 [[(2,false),(7,true)],[(2,true),(4,true)],[(4,true)]]).length = 96 := by decide
end GIRTests.OccurrenceMultiplicity
