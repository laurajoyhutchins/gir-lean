import GIR.SAT.OccurrenceBounds

namespace GIRTests.OccurrenceBounds
open GIR.Counting GIR.SAT.Occurrence

private def shapeOK (n : Nat) (f : GIR.CNF.Formula) : Bool :=
  let r := reduce n f
  r.n == f.flatten.length &&
  decide (r.formula.length ≤ f.length + f.flatten.length) &&
  decide (r.formula.flatten.length ≤ 3 * f.flatten.length) &&
  (List.range r.n).all (fun j => occurrenceDegree r.formula j ≤ 3) &&
  r.formula.all (fun row => row.length ≤ 3 && (row.map Prod.fst).Nodup && row.all (fun l => l.1 < r.n))

private def repeated : GIR.CNF.Formula := [[(0,true),(0,true),(0,false)],[(0,true)]]
example : shapeOK 1 repeated = true := by decide
example : (reduce 1 repeated).n = 4 := by decide
example : (reduce 1 repeated).formula.length = 6 := by decide
example : (reduce 1 repeated).formula.flatten.length = 12 := by decide
example : (List.range 4).map (occurrenceDegree (reduce 1 repeated).formula) = [3,3,3,3] := by decide
example : shapeOK 7 [[(1,true),(1,false)],[(5,true)]] = true := by decide
example : (List.range 3).map (occurrenceDegree (reduce 7 [[(1,true),(1,false)],[(5,true)]]).formula) = [3,3,1] := by decide
example : shapeOK 0 [] = true := by decide
example : shapeOK 0 [[],[],[]] = true := by decide
example : (reduce 0 [[],[],[]]).formula.length = 3 := by decide
example : (reduce 0 [[],[],[]]).formula.flatten.length = 0 := by decide
example : shapeOK 4 [[(3,false)],[],[(3,true),(2,false)]] = true := by decide
example : occurrenceDegree (reduce 4 repeated).formula 99 = 0 := by decide

end GIRTests.OccurrenceBounds
