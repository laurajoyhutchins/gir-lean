import GIR.Complexity.Composition.NumberedMachine
import GIR.Complexity.Composition.CompactReplay
import GIR.Contract.DIMACS

open GIR.Contract.V1 GIR.Complexity.ConstructiveHost GIR.Complexity.FiniteReplay

/-- Tiny independent fixtures with known counts. No exhaustive reference
counter is used during replay. The narrow cases invoke the actual GIR path. -/
private def fixtures : List (String × CNF × Nat) :=
  [("empty", ⟨0, []⟩, 1),
   ("empty-clause", ⟨0, [[]]⟩, 0),
   ("unused", ⟨2, []⟩, 4),
   ("unit", ⟨1, [[(0, true)]]⟩, 1),
   ("binary-index", ⟨3, [[(2, false)]]⟩, 4),
   ("narrow", ⟨3, [[(0, true), (1, false)], [(2, true)]]⟩, 3),
   ("wide", ⟨2, [[(0, true), (0, true), (0, true), (0, true)]]⟩, 2)]

/-- Execute a real DIMACS CNF using exactly the same numbered program.
The output is rendered in its canonical binary notation (most significant bit first). -/
private def replayFile (path budget : String) (useCompact : Bool) : IO UInt32 := do
  let some fuel := budget.toNat? | do
    IO.eprintln "invalid TM2 transition budget"
    return 2
  let text ← IO.FS.readFile path
  match GIR.Contract.DIMACS.parse text with
  | .error message =>
    IO.eprintln message
    return 2
  | .ok f =>
    let result := if useCompact then
      GIR.Complexity.CompactReplay.runCompact executableMachine (encodeCNF f) fuel
      else run executableMachine (encodeCNF f) fuel
    match result with
    | none =>
      IO.eprintln s!"TM2 transition budget exhausted or no transition ({fuel})"
      return 3
    | some (steps, output) =>
      let digits := String.ofList (output.reverse.map fun b => if b then '1' else '0')
      IO.println s!"0b{digits}"
      IO.eprintln s!"TM2 transitions: {steps}"
      return 0

/-- Opt-in native diagnostic. Never enumerate the complete label table. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["info"] =>
    let P := executableMachine
    IO.println s!"labels: {P.labelMax + 1}"
    IO.println s!"stacks: {P.stackMax + 1}"
    IO.println s!"local states: {P.stateMax + 1}"
    return 0
  | ["file", path, budget] => replayFile path budget false
  | ["compact-file", path, budget] => replayFile path budget true
  | [name, budget] =>
    let some fuel := budget.toNat? | do
      IO.eprintln "invalid TM2 transition budget"
      return 2
    let some (_, f, expected) := fixtures.find? (fun p => p.1 == name) | do
      IO.eprintln "unknown fixture"
      return 2
    match run executableMachine (encodeCNF f) fuel with
    | none =>
      IO.eprintln s!"TM2 transition budget exhausted or no transition ({fuel})"
      return 3
    | some (steps, output) =>
      unless output == encodeAnswer expected do
        IO.eprintln s!"unexpected output: {repr output}"
        return 4
      IO.println s!"{name}: count={expected}, TM2 transitions={steps}"
      return 0
  | _ =>
    IO.eprintln "usage: gir_machine_replay info | FIXTURE MAX_TM2_STEPS"
    IO.eprintln "       gir_machine_replay (file|compact-file) FILE.cnf MAX_TM2_STEPS"
    IO.eprintln "fixtures: empty empty-clause unused unit binary-index narrow wide"
    return 2
