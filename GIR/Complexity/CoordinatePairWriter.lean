import GIR.Complexity.CoordinatePairReader
import GIR.Complexity.ProducerFrameMachine

/-! P08: emit a computed coordinate into a reversed record accumulator
and clear the two operand words. The accumulator has a dedicated port
outside the paired reader and arithmetic workspace. -/
namespace GIR.Complexity.CoordinatePairWriter
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpNormalizeProgram (filterState)

abbrev Data := StructuredProgram.State 16 13
abbrev Code := Cmd 16 13

def writerRegs : Fin 3 → Fin 16 := ![14,15,13]
def writerStacks : Fin 4 → Fin 13 := ![8,9,12,10]
theorem writerRegs_inj : Function.Injective writerRegs := by decide
theorem writerStacks_inj : Function.Injective writerStacks := by decide

def writeReversed : Code :=
  liftCommand ProducerFrameMachine.recordCons 3 2 writerRegs writerStacks

/-- The physical writer consumes the reversed result word and prepends
its escaped record to the accumulator. Every other stack is framed. -/
theorem writeReversed_eval (d : Data) (bits : List Bool)
    (hw : d.stacks 10 = bits.reverse) :
    ∃ e : Data, Eval writeReversed (5*bits.length+8) d e ∧
      e.stacks = Function.update
        (Function.update d.stacks 12 (true :: (Encoding.frame bits ++ d.stacks 12))) 10 [] := by
  let a := filterState (d.regs 14) (d.regs 15) (d.regs 13)
    (d.stacks 8) (d.stacks 9) (d.stacks 12) bits.reverse
  have hproj : projectState writerRegs writerStacks d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> first | rfl | exact hw
  let b := filterState true false (d.regs 13)
    (d.stacks 8) (d.stacks 9) (true :: (Encoding.frame bits ++ d.stacks 12)) []
  have h := ProducerFrameMachine.recordCons_eval bits (d.stacks 8) (d.stacks 9)
    (d.stacks 12) (d.regs 14) (d.regs 15) (d.regs 13)
  change Eval ProducerFrameMachine.recordCons (5*bits.length+7) a b at h
  rw [← hproj] at h
  let e := embedState writerRegs writerStacks d b
  have he := eval_liftCommand_from_state ProducerFrameMachine.recordCons 3 2
    writerRegs writerStacks d writerRegs_inj writerStacks_inj h
  refine ⟨e,?_,?_⟩
  · simpa only [writeReversed, Nat.add_assoc] using he
  · funext i
    by_cases hi : ∃ j : Fin 4, writerStacks j = i
    · obtain ⟨j,rfl⟩ := hi
      have hh := embedState_stack writerRegs writerStacks d b writerStacks_inj j
      fin_cases j <;> simpa [e,b,writerStacks,filterState] using hh
    · rw [show e.stacks i = d.stacks i from
        embedState_stack_frame writerRegs writerStacks d b i hi]
      have h12 : i ≠ 12 := by intro h; exact hi ⟨2,h.symm⟩
      have h10 : i ≠ 10 := by intro h; exact hi ⟨3,h.symm⟩
      simp [h12,h10]

def clear (i : Fin 13) : Code :=
  .call (StackRoutines.clearProgram i 14 15)

theorem clear_eval (i : Fin 13) (d : Data) :
    ∃ e : Data, Eval (clear i) (2*(d.stacks i).length+3) d e ∧
      e.stacks = Function.update d.stacks i [] := by
  let e : Data := ⟨readRegs d.regs 14 15 none, StackRoutines.clearStacks i d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run i 14 15 d.regs d.stacks),?_⟩
  rfl

def reverseResult : Code :=
  .call (StackRoutines.transferProgram 2 10 14 15)

theorem reverseResult_eval (d : Data) (h10 : d.stacks 10 = []) :
    ∃ e : Data, Eval reverseResult (3*(d.stacks 2).length+3) d e ∧
      e.stacks = Function.update (Function.update d.stacks 2 []) 10 (d.stacks 2).reverse := by
  let e : Data := ⟨readRegs d.regs 14 15 none,StackRoutines.transferStacks 2 10 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.transfer_run 2 10 14 15
    (by decide) (by decide) d.regs d.stacks),?_⟩
  funext i
  fin_cases i <;> simp [e,StackRoutines.transferStacks,h10]

def command : Code := .seq reverseResult
  (.seq writeReversed (.seq (clear 0) (clear 1)))

/-- The whole emit-and-cleanup boundary. Input ports 0,1,2 and parser
scratch 10 are empty afterwards. The accumulator is extended in reverse
visitation order. No input cursor or other stack is touched. -/
theorem command_eval (d : Data) (h10 : d.stacks 10 = []) :
    ∃ e : Data, Eval command
      (2*((d.stacks 0).length+(d.stacks 1).length)+8*(d.stacks 2).length+17) d e ∧
      e.stacks 0 = [] ∧ e.stacks 1 = [] ∧ e.stacks 2 = [] ∧ e.stacks 10 = [] ∧
      e.stacks 12 = true :: (Encoding.frame (d.stacks 2) ++ d.stacks 12) ∧
      (∀ i : Fin 13, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 10 → i ≠ 12 →
        e.stacks i = d.stacks i) := by
  obtain ⟨a,ha,has⟩ := reverseResult_eval d h10
  have ha10 : a.stacks 10 = (d.stacks 2).reverse := by simp [has]
  obtain ⟨b,hb,hbs⟩ := writeReversed_eval a (d.stacks 2) ha10
  obtain ⟨c,hc,hcs⟩ := clear_eval 0 b
  obtain ⟨e,he,hes⟩ := clear_eval 1 c
  have hb0 : b.stacks 0 = d.stacks 0 := by simp [hbs,has]
  have hc1 : c.stacks 1 = d.stacks 1 := by simp [hcs,hbs,has]
  rw [hb0] at hc
  rw [hc1] at he
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_⟩
  · have hcost : (3*(d.stacks 2).length+3)+
        ((5*(d.stacks 2).length+8)+
          ((2*(d.stacks 0).length+3)+(2*(d.stacks 1).length+3))) =
        2*((d.stacks 0).length+(d.stacks 1).length)+8*(d.stacks 2).length+17 := by omega
    rw [← hcost]
    exact ha.seq (hb.seq (hc.seq he))
  · simp [hes,hcs]
  · simp [hes]
  · simp [hes,hcs,hbs,has]
  · simp [hes,hcs,hbs]
  · simp [hes,hcs,hbs,has]
  · intro i h0 h1 h2 h10' h12
    simp [hes,hcs,hbs,has,h0,h1,h2,h10',h12]

#print axioms writeReversed_eval
#print axioms clear_eval
#print axioms reverseResult_eval
#print axioms command_eval
end GIR.Complexity.CoordinatePairWriter
