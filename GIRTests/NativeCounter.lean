import GIR.Complexity.Composition.NativeCounter
import GIR.Contract.DIMACS

namespace GIRTests.NativeCounter
open GIR.Contract.V1 GIR.Complexity.NativeCounter

private def parseBits (text : String) : Option Word :=
  match GIR.Contract.DIMACS.parse text with
  | .ok f => some (encodeCNF f)
  | .error _ => none

#guard parseBits "c comment\np cnf 3 2\n1 -3\n1 0\n0\n" ==
  some (encodeCNF ⟨3, [[(0,true),(2,false),(0,true)],[]]⟩)
#guard parseBits "p cnf 0 0\n" == some (encodeCNF ⟨0, []⟩)
#guard parseBits "p cnf 1 1\n2 0\n" == none
#guard parseBits "p cnf 1 1\n1\n" == none
#guard parseBits "p cnf 1 2\n1 0\n" == none

private def check (text : String) (expected : Nat) : IO Unit := do
  let .ok f := GIR.Contract.DIMACS.parse text | throw (IO.userError "DIMACS fixture rejected")
  let some (_, result) := countFor f 100000 | throw (IO.userError "counter exhausted")
  unless result == expected do
    throw (IO.userError s!"expected {expected}, got {result}")

-- Force native compilation of the actual typed counter, not the reference count.
#eval check "p cnf 0 0\n" 1
#eval check "p cnf 0 1\n0\n" 0
#eval check "p cnf 2 0\n" 4
#eval check "p cnf 1 1\n1 0\n" 1
#eval check "p cnf 2 1\n1 1 1 1 0\n" 2

end GIRTests.NativeCounter
