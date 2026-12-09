import GIR.Complexity.Machine.ProducerAxisWord

/-! One fixed command from the runtime axis digit and actual outer-product
execution to the accumulated reverse batch stream. The controller digit
is preserved, and all three framing scratch ports are cleared. -/
namespace GIR.Complexity.ProducerAxisBatchLink
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState)
open ContractionBatch (Batch)
open ProducerBatchLink (batchRegs batchRegs_inj appendSteps)

abbrev Data := State 74 60
abbrev Code := Cmd 74 60

def oldStacks : Fin 57 → Fin 60 := Fin.castAdd 3
def axisStacks : Fin 4 → Fin 60 := ![57,58,55,59]
theorem oldStacks_inj : Function.Injective oldStacks := Fin.castAdd_injective 57 3
theorem axisStacks_inj : Function.Injective axisStacks := by decide

def oldView (d : Data) : ProducerBatchLink.Data := projectState id oldStacks d
def prepare : Code := liftCommand ProducerAxisWord.command 0 2 batchRegs axisStacks
def command (producer : Cmd 71 53) : Code :=
  .seq prepare (liftCommand (ProducerBatchLink.appendProduced producer) 52 53 id oldStacks)

theorem prepare_eval (d : Data) (b : Batch)
    (hd : d.stacks 57 = ProducerAxisWord.digitWord b.axis)
    (h55 : d.stacks 55 = []) (h58 : d.stacks 58 = []) (h59 : d.stacks 59 = []) :
    ∃ e, Eval prepare (10*(b.axis+1)+12) d e ∧
      e.stacks 55 = b.axisWord.reverse ∧ e.stacks 57 = d.stacks 57 ∧
      e.stacks 58 = [] ∧ e.stacks 59 = [] ∧
      (∀ i : Fin 60, i.val < 55 ∨ i = 56 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 74, i.val < 71 → e.regs i = d.regs i) := by
  let v := d.regs 71
  let p := d.regs 72
  let flag := d.regs 73
  let w := ProducerAxisWord.digitWord b.axis
  have hs : projectState batchRegs axisStacks d = filterState v p flag w [] [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i
      · exact hd
      · exact h58
      · exact h55
      · exact h59
  let z := filterState true true flag w [] b.axisWord.reverse []
  have he := ProducerAxisWord.batch_axis_eval b v p flag
  rw [← hs] at he
  let e := embedState batchRegs axisStacks d z
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := eval_liftCommand_from_state ProducerAxisWord.command 0 2
      batchRegs axisStacks d batchRegs_inj axisStacks_inj he
    simpa only [prepare, Nat.add_assoc] using h
  · exact embedState_stack batchRegs axisStacks d z axisStacks_inj 2
  · exact (embedState_stack batchRegs axisStacks d z axisStacks_inj 0).trans hd.symm
  · exact embedState_stack batchRegs axisStacks d z axisStacks_inj 1
  · exact embedState_stack batchRegs axisStacks d z axisStacks_inj 3
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    rcases hi with h | h
    · have hl : 55 ≤ (axisStacks j).val := by fin_cases j <;> decide
      rw [hj] at hl; omega
    · have hn : ∀ j : Fin 4, axisStacks j ≠ 56 := by decide
      exact hn j (hj.trans h)
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hl : 71 ≤ (batchRegs j).val := by fin_cases j <;> decide
    rw [hj] at hl; omega

/-- A measured controller callback on one axis digit. The product premise
is the actual fixed command's Eval trace from the initial product view;
axis preparation preserves that view exactly. -/
theorem command_eval (producer : Cmd 71 53) (d : Data)
    (b : Batch) (acc : List (List Bool)) (work : List Bool)
    (t : Nat) (out : State 71 53)
    (hp : Eval producer t (ProducerBatchLink.productView (oldView d)) out)
    (hout : out.stacks 0 = encodeRecords (b.terms.map TermWords.payload))
    (hacc : d.stacks 53 = encodeRecords acc) (hw : d.stacks 54 = work)
    (hd : d.stacks 57 = ProducerAxisWord.digitWord b.axis)
    (h55 : d.stacks 55 = []) (h58 : d.stacks 58 = []) (h59 : d.stacks 59 = []) :
    ∃ e, Eval (command producer)
        ((10*(b.axis+1)+12)+(t+1+(appendSteps b+1)+1)) d e ∧
      e.stacks 53 = encodeRecords (b.payload::acc) ∧ e.stacks 54 = work ∧
      e.stacks 0 = [] ∧ e.stacks 55 = [] ∧ e.stacks 56 = d.stacks 56 ∧
      e.stacks 57 = d.stacks 57 ∧ e.stacks 58 = [] ∧ e.stacks 59 = [] := by
  obtain ⟨a,ha,ha55,ha57,ha58,ha59,hs,hr⟩ := prepare_eval d b hd h55 h58 h59
  have hpv : ProducerBatchLink.productView (oldView a) =
      ProducerBatchLink.productView (oldView d) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      exact hr (ProducerBatchLink.productRegs i) i.isLt
    · funext i
      exact hs (oldStacks (ProducerBatchLink.productStacks i)) (Or.inl (by
        change i.val < 55
        have := i.isLt; omega))
  rw [← hpv] at hp
  obtain ⟨z,hz,hz53,hz54,hz0,hz55,hz56,_,_⟩ :=
    ProducerBatchLink.appendProduced_eval producer (oldView a) b acc work t out hp hout
      ((hs 53 (Or.inl (by decide))).trans hacc)
      ((hs 54 (Or.inl (by decide))).trans hw) ha55
  let e := embedState id oldStacks a z
  have he := eval_liftCommand_from_state (ProducerBatchLink.appendProduced producer) 52 53
    id oldStacks a Function.injective_id oldStacks_inj hz
  have hf (i : Fin 60) (hi : 57 ≤ i.val) : e.stacks i = a.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have h : (oldStacks j).val < 57 := j.isLt
    rw [hj] at h; omega
  refine ⟨e,ha.seq he,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (embedState_stack id oldStacks a z oldStacks_inj 53).trans hz53
  · exact (embedState_stack id oldStacks a z oldStacks_inj 54).trans hz54
  · exact (embedState_stack id oldStacks a z oldStacks_inj 0).trans hz0
  · exact (embedState_stack id oldStacks a z oldStacks_inj 55).trans hz55
  · exact (embedState_stack id oldStacks a z oldStacks_inj 56).trans
      (hz56.trans (hs 56 (Or.inr rfl)))
  · exact (hf 57 (by decide)).trans ha57
  · exact (hf 58 (by decide)).trans ha58
  · exact (hf 59 (by decide)).trans ha59

#print axioms prepare_eval
#print axioms command_eval
end GIR.Complexity.ProducerAxisBatchLink
