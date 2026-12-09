import GIR.Complexity.Machine.InsertionRecordInspection
import GIR.Complexity.Machine.ProducerFrameMachine

/-! Physical hit/miss dispatch for the inspected record. A miss emits the
exact saved payload onto the reversed inspected-list accumulator and
clears its parsed magnitude. A hit discards the saved payload but keeps
the parsed magnitude and sign for the arithmetic stage. Neither branch
touches the unread source or the query. -/
namespace GIR.Complexity.InsertionRecordDispatch
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open TermHeaderMachine (Data Code)
open SubexpNormalizeProgram (filterState emitRecordProgram emitRecord_trace)

def emitRegs : Fin 3 → Fin 16 := Fin.castAdd 13
def emitStacks : Fin 4 → Fin 12 := ![0,7,10,5]
theorem emitRegs_inj : Function.Injective emitRegs := Fin.castAdd_injective 3 13
theorem emitStacks_inj : Function.Injective emitStacks := by decide

def emitSaved : Code := .call (ProgramLinking.liftProgram emitRecordProgram emitRegs emitStacks)
def clearMagnitude : Code := .call (StackRoutines.clearProgram 4 0 1)
def clearSaved : Code := .call (StackRoutines.clearProgram 5 0 1)
def miss : Code := .seq emitSaved clearMagnitude
def command : Code := .ite 4 clearSaved miss

theorem emitSaved_eval (d : Data) (bits : List Bool)
    (h : d.stacks 5 = bits.reverse) :
    ∃ e : Data, Eval emitSaved (5*bits.length+7) d e ∧
      e.stacks 10 = true :: (Encoding.frame bits ++ d.stacks 10) ∧
      e.stacks 5 = [] ∧
      (∀ i : Fin 12, i ≠ 5 → i ≠ 10 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, 3 ≤ i.val → e.regs i = d.regs i) := by
  let a := filterState (d.regs 0) (d.regs 1) (d.regs 2)
    (d.stacks 0) (d.stacks 7) (d.stacks 10) bits.reverse
  let b := filterState true false (d.regs 2)
    (d.stacks 0) (d.stacks 7) (true :: (Encoding.frame bits ++ d.stacks 10)) []
  let e := embedState emitRegs emitStacks d b
  have ha : embedState emitRegs emitStacks d a = d := by
    apply embedState_eq_of_ports emitRegs emitStacks d d a emitRegs_inj emitStacks_inj
    · intro i; fin_cases i <;> rfl
    · intros; rfl
    · intro i; fin_cases i <;> first | rfl | exact h
    · intros; rfl
  have he := eval_call_lifted emitRecordProgram emitRegs emitStacks d
    emitRegs_inj emitStacks_inj (emitRecord_trace bits (d.stacks 0) (d.stacks 7)
      (d.stacks 10) (d.regs 0) (d.regs 1) (d.regs 2))
  change Eval emitSaved (5*bits.length+7) (embedState emitRegs emitStacks d a) e at he
  rw [ha] at he
  refine ⟨e,he,embedState_stack emitRegs emitStacks d b emitStacks_inj 2,
    embedState_stack emitRegs emitStacks d b emitStacks_inj 3,?_,?_⟩
  · intro i h5 h10
    by_cases h0 : i = 0
    · subst i
      exact embedState_stack emitRegs emitStacks d b emitStacks_inj 0
    by_cases h7 : i = 7
    · subst i
      exact embedState_stack emitRegs emitStacks d b emitStacks_inj 1
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h7 hj.symm
    · exact h10 hj.symm
    · exact h5 hj.symm
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    change j.val = i.val at hv
    omega

def cleared (port : Fin 12) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks port d.stacks⟩

theorem clear_eval (port : Fin 12) (d : Data) :
    Eval (.call (StackRoutines.clearProgram port 0 1))
      (2*(d.stacks port).length+3) d (cleared port d) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

theorem dispatch_eval (d : Data) (bits : List Bool)
    (h : d.stacks 5 = bits.reverse) :
    ∃ (t : Nat) (e : Data), Eval command t d e ∧
      t ≤ 5*bits.length+2*(d.stacks 4).length+11 ∧
      e.stacks 5 = [] ∧
      e.stacks 4 = (if d.regs 4 then d.stacks 4 else []) ∧
      e.stacks 10 = (if d.regs 4 then d.stacks 10
        else true :: (Encoding.frame bits ++ d.stacks 10)) ∧
      (∀ i : Fin 12, i ≠ 4 → i ≠ 5 → i ≠ 10 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 16, 3 ≤ i.val → e.regs i = d.regs i) := by
  cases hf : d.regs 4
  · obtain ⟨a,ha,ha10,ha5,has,har⟩ := emitSaved_eval d bits h
    let e := cleared 4 a
    have he : Eval clearMagnitude (2*(a.stacks 4).length+3) a e := clear_eval 4 a
    have h4 : a.stacks 4 = d.stacks 4 := has 4 (by decide) (by decide)
    refine ⟨(5*bits.length+7)+(2*(a.stacks 4).length+3)+1,e,
      Eval.ite_false hf (ha.seq he),?_,?_,?_,?_,?_,?_⟩
    · rw [h4]; omega
    · simp [e,cleared,StackRoutines.clearStacks,ha5]
    · simp [e,cleared,StackRoutines.clearStacks]
    · simp [e,cleared,StackRoutines.clearStacks,ha10]
    · intro i h4 h5 h10
      simpa [e,cleared,StackRoutines.clearStacks,h4] using has i h5 h10
    · intro i hi
      have h0 : i ≠ 0 := by intro hh; subst i; omega
      have h1 : i ≠ 1 := by intro hh; subst i; omega
      simpa [e,cleared,readRegs,h0,h1] using har i hi
  · let e := cleared 5 d
    have he : Eval clearSaved (2*(d.stacks 5).length+3) d e := clear_eval 5 d
    refine ⟨2*(d.stacks 5).length+4,e,?_,?_,?_,?_,?_,?_,?_⟩
    · exact Eval.ite_true hf he
    · rw [h,List.length_reverse]; omega
    · simp [e,cleared,StackRoutines.clearStacks]
    · simp [e,cleared,StackRoutines.clearStacks]
    · simp [e,cleared,StackRoutines.clearStacks]
    · intro i h4 h5 h10
      simp [e,cleared,StackRoutines.clearStacks,h5]
    · intro i hi
      have h0 : i ≠ 0 := by intro hh; subst i; omega
      have h1 : i ≠ 1 := by intro hh; subst i; omega
      simp [e,cleared,readRegs,h0,h1]

#print axioms emitSaved_eval
#print axioms clear_eval
#print axioms dispatch_eval
end GIR.Complexity.InsertionRecordDispatch
