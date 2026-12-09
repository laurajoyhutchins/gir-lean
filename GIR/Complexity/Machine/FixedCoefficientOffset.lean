import GIR.Complexity.Machine.FixedCoefficientAccess
import OAI.Algorithms.SubexponentialSAT.CounterForPrograms

/-! Generate the actual unary bit offset from the binary cell index.
The width word is preserved and each repetition is a measured copy.
Use the existing measured finite iterator, not a specialized loop proof. -/
namespace GIR.Complexity.FixedCoefficientOffset
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram CounterPrograms CounterForPrograms

abbrev Data := StructuredProgram.State 5 5
abbrev Code := Cmd 5 5

def ports : CounterForPrograms.Ports 5 5 where
  register := ⟨![0,1,2],by decide⟩
  counter := 0
  scratch := 1
  counter_ne_scratch := by decide

/-- The distinct controller and copy scratch ports are fixed. -/
def body : Code := .call (StackRoutines.copyProgram 2 3 4 3 4)
def command : Code := CounterForPrograms.forCmd ports body

def invariant (w : Nat) (j : Nat) (d : Data) : Prop :=
  d.stacks 2 = List.replicate w true ∧
  d.stacks 3 = List.replicate (j*w) true ∧ d.stacks 4 = []

theorem stable (w : Nat) : CounterForPrograms.FrameStable ports (invariant w) := by
  intro j a b h ha
  unfold invariant at ha ⊢
  rw [← h 2 (by decide) (by decide), ← h 3 (by decide) (by decide),
    ← h 4 (by decide) (by decide)]
  exact ha

theorem body_spec (w : Nat) : CounterForPrograms.BodySpec ports body (invariant w)
    (fun _ => 7*w+5) := by
  intro j d hd hs _
  let e : Data := ⟨readRegs d.regs 3 4 none, StackRoutines.copyStacks 2 3 d.stacks⟩
  have he : Eval body (7*(d.stacks 2).length+5) d e :=
    .call _ (ListRegisterProgram.copy_run 2 3 4 3 4
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks hd.2.2)
  rw [hd.1,List.length_replicate] at he
  refine ⟨7*w+5,e,Nat.le_refl _,he,?_,?_,?_⟩
  · simp [e,ports,StackRoutines.copyStacks]
  · simpa [e,ports,StackRoutines.copyStacks] using hs
  · refine ⟨?_,?_,?_⟩
    · simp [e,StackRoutines.copyStacks,hd.1]
    · simp only [e,StackRoutines.copyStacks,Function.update_same,hd.1,hd.2.1,
        ← List.replicate_add]
      rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · simp [e,StackRoutines.copyStacks,hd.2.2]

/-- The charge includes both unary output construction and binary
decrement/zero testing. No multiplication is a primitive instruction. -/
theorem command_eval (w : Nat) (d : Data)
    (hs : d.stacks ports.scratch = []) (hi : invariant w 0 d) :
    ∃ t e, Eval command t d e ∧
      invariant w (value (d.stacks ports.counter)) e ∧
      value (e.stacks ports.counter) = 0 ∧
      (e.stacks ports.counter).length = (d.stacks ports.counter).length ∧
      e.stacks ports.scratch = [] ∧
      t ≤ value (d.stacks ports.counter)*(7*w+5) +
        (value (d.stacks ports.counter)+1)*(16*(d.stacks ports.counter).length+16) := by
  obtain ⟨t,e,he,hi,hz,hl,hs',ht⟩ :=
    CounterForPrograms.for_correct ports body (invariant w) (fun _ => 7*w+5)
      (stable w) (body_spec w) d hs hi
  rw [CounterForPrograms.budgetSum_const] at ht
  exact ⟨t,e,he,hi,hz,hl,hs',ht⟩

def program := compiled command 0 3
#print axioms stable
#print axioms body_spec
#print axioms command_eval
end GIR.Complexity.FixedCoefficientOffset
