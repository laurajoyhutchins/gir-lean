import GIR.Results.BoundedOccurrence
import GIR.SAT.Reduction
import GIR.Geography.Embedding

namespace GIRTests.OccurrenceAdmission
open GIR.Counting GIR.SAT.Occurrence GIR.Geography

private def graphOK (n : Nat) (f : GIR.CNF.Formula) : Bool :=
  let r := reduce n f
  validGraph r.n (r.formula.map (List.map Prod.fst))

example : graphOK 0 [] = true := by decide
example : graphOK 0 [[]] = true := by decide
example : graphOK 5 [[(2,true),(2,false),(2,true)],[],[(2,false)]] = true := by decide
example : oracle 5 [[(2,true),(2,false),(2,true)],[(4,false)]] = 16 := by decide
example : oracle 5 [[(2,true),(2,false),(2,true)],[(4,false)]] =
    2^(reduce 5 [[(2,true),(2,false),(2,true)],[(4,false)]]).unused *
    oracle (reduce 5 [[(2,true),(2,false),(2,true)],[(4,false)]]).n
      (reduce 5 [[(2,true),(2,false),(2,true)],[(4,false)]]).formula :=
  oracle_eq_unusedFactor_mul_reducedOracle _ _ (by decide)
end GIRTests.OccurrenceAdmission
