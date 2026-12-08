import GIR.SAT.AssignmentTransport

namespace GIRTests.AssignmentTransport
open GIR.SAT.Occurrence GIR.Counting

private def f : GIR.CNF.Formula := [[(2,true),(2,false),(2,true)],[(4,false)]]
private def r := reduce 6 f
private def assignment (m : Nat) : Nat → Bool := fun j => m.testBit j

example : copyGroup r.originals 2 = [0,1,2] := by decide
example : copyGroup r.originals 4 = [3] := by decide
example : copyGroup r.originals 5 = [] := by decide
example : (List.range 64).all (fun m =>
    satisfies (liftAssignment r.originals (assignment m)) r.formula == satisfies (assignment m) f) = true := by decide
example : (List.range 16).filter (fun m => satisfies (assignment m) r.formula) = [0,7] := by decide
example : (List.range 16).all (fun m => !satisfies (assignment m) r.formula ||
    ((List.range r.n).all fun j =>
      liftAssignment r.originals (projectAssignment r.originals (assignment m)) j == assignment m j)) = true := by decide
example : projectAssignment r.originals (assignment 7) 5 = false := by decide
example : satisfies (assignment 0) (reduce 0 []).formula = true := by decide
example : satisfies (assignment 0) (reduce 0 [[]]).formula = false := by decide
-- Invalid input can leave an undeclared group unconstrained: reverse transport
-- requires validInput, not merely satisfaction of the reduced clauses.
example : validInput 1 [[(1,true)],[(1,false)]] = false := by decide
example : satisfies (assignment 1) (reduce 1 [[(1,true)],[(1,false)]]).formula = true := by decide
end GIRTests.AssignmentTransport
