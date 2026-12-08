import GIR.SAT.Reduction

/-! Regression fixtures for the actual generated implication clauses. -/
namespace GIRTests.OccurrenceCycle
open GIR.SAT.Occurrence

private def accepts (ids : List Nat) (mask : Nat) : Bool :=
  (cycle ids).all fun row => row.any fun l => mask.testBit l.1 == l.2

-- Empty and singleton groups have no extra constraints.
example : cycle [] = [] := rfl
example : cycle [4] = [] := rfl
example : ([0, 1].filter (accepts [0])).length = 2 := by decide

-- Exhaustively enumerate assignments to two, three and four distinct copies.
example : (List.range 4).filter (accepts [0, 1]) = [0, 3] := by decide
example : (List.range 8).filter (accepts [0, 1, 2]) = [0, 7] := by decide
example : (List.range 16).filter (accepts [0, 1, 2, 3]) = [0, 15] := by decide

-- The closing edge rejects a false-to-true open path.
example : path (fun j => j != 0) 0 [1, 2] = true := by decide
example : accepts [0, 1, 2] 6 = false := by decide

-- Neither sorted nor distinct identifiers are needed for consistency.
example : (List.range 8).filter (accepts [2, 0, 2, 1]) = [0, 7] := by decide

end GIRTests.OccurrenceCycle
