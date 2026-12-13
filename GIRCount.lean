import GIR.Complexity.Composition.NativeCounter
import GIR.Contract.DIMACS

open GIR.Complexity.NativeCounter

/-- Native benchmark entry point. The finite step budget is explicit. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path, budget] =>
    let some fuel := budget.toNat? | do
      IO.eprintln "invalid typed-step budget"
      return 2
    let text ← IO.FS.readFile path
    match GIR.Contract.DIMACS.parse text with
    | .error message =>
      IO.eprintln message
      return 2
    | .ok f =>
      match countFor f fuel with
      | none =>
        IO.eprintln s!"typed-step budget exhausted ({fuel})"
        return 3
      | some (steps, count) =>
        IO.println s!"{count}"
        IO.eprintln s!"typed steps: {steps}"
        return 0
  | _ =>
    IO.eprintln "usage: gir_count FILE.cnf MAX_TYPED_STEPS"
    return 2
