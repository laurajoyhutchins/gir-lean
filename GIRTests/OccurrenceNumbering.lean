import GIR.SAT.OccurrenceNumbering

/-! Raw-source regression fixtures adapted from earlier parsimonious reduction
    and free-variable projection tests. No CNF normalization. -/
namespace GIRTests.OccurrenceNumbering
open GIR.SAT.Occurrence GIR.Counting

private def duplicated : GIR.CNF.Formula := [[(2,true),(2,true),(2,false)],[],[(7,false)]]
example : numberRows duplicated 5 = [[(5,true),(6,true),(7,false)],[],[(8,false)]] := by decide
example : (reduce 8 duplicated).originals = [2,2,2,7] := by decide
example : (reduce 8 duplicated).unused = 6 := by decide
example : (reduce 8 duplicated).n = 4 := by decide
example : numberRows [] 10 = [] := rfl
example : numberRows [[],[]] 10 = [[],[]] := rfl
example : (reduce 3 []).unused = 3 := by decide
example : (reduce 3 [[]]).formula = [[]] := by decide

-- The old projection fixture, converted from one-based signed literals.
private def sparse : GIR.CNF.Formula := [[(2,false),(7,true)],[(2,true),(4,true)],[(4,true)]]
example : (reduce 8 sparse).originals = [2,7,2,4,4] := by decide
example : (reduce 8 sparse).unused = 5 := by decide
example : numberRows sparse 0 = [[(0,false),(1,true)],[(2,true),(3,true)],[(4,true)]] := by decide

end GIRTests.OccurrenceNumbering
