import GIR.Complexity.Machine.MeasuredIteration
import GIR.Complexity.Machine.ProducerControlTraversal

/-! Measured lifting of the proved ordered controller walks. The remaining
local obligation is a real Eval witness for each body transition with the
physical frame invariant. The loop bound charges every guard including
the final false guard. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls GIR.Counting

/-- Physical mask ports plus a caller-chosen accumulator frame relation.
No arbitrary interpretation of the depth, budget, or path is allowed. -/
def MaskRep {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (c : MaskCursor β) (d : State r s) : Prop :=
  d.regs p.running = c.running ∧ d.regs p.down = c.down ∧
  d.stacks p.remaining = List.replicate c.remaining true ∧
  d.stacks p.budget = List.replicate c.cap true ∧
  d.stacks p.path = c.path ∧ A c.acc d

/-- The actual unary-delimited digit, radix, and remaining-option archives. -/
def ChoiceRep {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (c : ChoiceCursor β) (d : State r s) : Prop :=
  d.regs p.running = c.running ∧ d.regs p.down = c.down ∧
  d.stacks p.remaining = radixWords c.remaining ∧
  d.stacks p.budget = radixWords c.budget ∧
  d.stacks p.path = radixWords c.digits ∧ A c.acc d

end GIR.Complexity.ProducerControl
