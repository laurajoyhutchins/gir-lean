import GIR.Contract.Specification

/-! Bounded diagnostic replay of the frozen finite Boolean-stack semantics.
The budget counts actual TM2 transitions, not typed counter steps.
No reference counting operation is called by this interpreter. -/
namespace GIR.Complexity.FiniteReplay
open GIR.Contract.V1 Turing

abbrev Configuration (P : Program) :=
  TM2.Cfg (fun _ : Fin (P.stackMax + 1) => Bool)
    (Fin (P.labelMax + 1)) (Fin (P.stateMax + 1))

/-- Return an observed halt with its exact transition count. An exhausted
budget is distinct from any output, including the encoding of zero. -/
def runFrom (P : Program) : Nat → Configuration P → Nat → Option (Nat × Word)
  | 0, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack) else none
  | fuel + 1, c, steps =>
    if c.l.isNone then some (steps, c.stk P.outputStack)
    else
      match TM2.step P.m c with
      | none => none
      | some next => runFrom P fuel next (steps + 1)

def run (P : Program) (input : Word) (fuel : Nat) : Option (Nat × Word) :=
  runFrom P fuel (initList P.toFinTM2 input) 0

end GIR.Complexity.FiniteReplay
