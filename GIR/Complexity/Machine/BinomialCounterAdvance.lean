import OAI.Algorithms.SubexponentialSAT.CounterForPrograms

/-! Advance the consecutive-binomial operands on fixed ports. The
existing binary borrow program preserves the positive factor's width.
One Boolean constant write and one push increment the unary divisor.
No normalization or host arithmetic is executed by this command. -/
namespace GIR.Complexity.BinomialCounterAdvance
open OAI.Algorithms.SubexponentialSAT
open BitProgram
abbrev Data := StructuredProgram.State 8 15

def incrementBase : StructuredProgram.Cmd 8 15 :=
  .seq (.atom (.set 0 true)) (.atom (.push 3 0))

def incremented (d : Data) : Data :=
  ⟨Function.update d.regs 0 true, Function.update d.stacks 3 (true :: d.stacks 3)⟩

theorem incrementBase_eval (d : Data) :
    StructuredProgram.Eval incrementBase 2 d (incremented d) := by
  have h := (StructuredProgram.Eval.atom (.set (0 : Fin 8) true) d).seq
    (StructuredProgram.Eval.atom (.push (3 : Fin 15) (0 : Fin 8)) _)
  have he : (StructuredProgram.Atom.push (3 : Fin 15) (0 : Fin 8)).eval
      ((StructuredProgram.Atom.set (0 : Fin 8) true).eval d) = incremented d := by
    simp [incremented,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  rw [he] at h
  exact h

theorem incremented_divisor (d : Data) (y : Nat)
    (h : d.stacks 3 = List.replicate y true) :
    (incremented d).stacks 3 = List.replicate (y+1) true := by
  simp [incremented,h,List.replicate_succ]

theorem incremented_frame (d : Data) (i : Fin 15) (h : i ≠ 3) :
    (incremented d).stacks i = d.stacks i := by
  simp [incremented,h]

def factorPorts : CounterForPrograms.Ports 8 15 where
  register := ⟨![0,1,2],by decide⟩
  counter := 1
  scratch := 10
  counter_ne_scratch := by decide

def advance : StructuredCalls.Cmd 8 15 :=
  .seq (CounterForPrograms.decrementCmd factorPorts) (.base incrementBase)

/-- The actual borrow and push update exactly the two operand stacks.
All arithmetic words and all other work stacks are preserved. A zero
factor is deliberately not admitted to the decrement. -/
theorem advance_eval (d : Data) (n j : Nat) (hj : j < n)
    (hf : CounterPrograms.value (d.stacks 1) = n-j)
    (hy : d.stacks 3 = List.replicate (j+1) true)
    (hs : d.stacks 10 = []) :
    ∃ t e, t ≤ 8*(d.stacks 1).length+10 ∧
      StructuredCalls.Eval advance t d e ∧
      CounterPrograms.value (e.stacks 1) = n-(j+1) ∧
      (e.stacks 1).length = (d.stacks 1).length ∧
      e.stacks 3 = List.replicate (j+2) true ∧ e.stacks 10 = [] ∧
      ∀ i : Fin 15, i ≠ 1 → i ≠ 3 → i ≠ 10 → e.stacks i = d.stacks i := by
  let a := CounterForPrograms.decrementResult factorPorts d
  have hd := CounterForPrograms.decrement_eval factorPorts d hs
  have ha : a.stacks 1 = CounterPrograms.ripple false (d.stacks 1) :=
    CounterForPrograms.decrementResult_counter factorPorts d
  have hs' : a.stacks 10 = [] := CounterForPrograms.decrementResult_scratch factorPorts d
  have hframe (i : Fin 15) (h1 : i ≠ 1) (h10 : i ≠ 10) : a.stacks i = d.stacks i :=
    CounterForPrograms.install_other_stack factorPorts d _ _ _ _ _ i h1 h10
  have hpos : 0 < CounterPrograms.value (d.stacks 1) := by omega
  have hv := CounterPrograms.value_decrement hpos
  have hw := CounterPrograms.decrement_length hpos
  have htime := CounterPrograms.rippleCost_le false (d.stacks 1)
  have hi := StructuredCalls.Eval.base (incrementBase_eval a)
  have he := StructuredCalls.Eval.seq hd hi
  refine ⟨CounterPrograms.rippleCost false (d.stacks 1)+1+2,incremented a,
    by omega,he,?_,?_,?_,?_,?_⟩
  · rw [incremented_frame a 1 (by decide),ha]
    omega
  · rw [incremented_frame a 1 (by decide),ha,hw]
  · exact incremented_divisor a (j+1) ((hframe 3 (by decide) (by decide)).trans hy)
  · rw [incremented_frame a 10 (by decide),hs']
  · intro i h1 h3 h10
    exact (incremented_frame a i h3).trans (hframe i h1 h10)

#print axioms incrementBase_eval
#print axioms incremented_divisor
#print axioms incremented_frame
#print axioms advance_eval
end GIR.Complexity.BinomialCounterAdvance
