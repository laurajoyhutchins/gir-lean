import GIR.Complexity.Machine.RawInputDFS
import GIR.Complexity.Parameters.PhysicalScheduleBank

/-! Load the measured schedule bank from the preserved binary ambient
word. The threshold and dimension are written directly to the native
DFS ports. The schedule scratch is physically cleared after the call. -/
namespace GIR.Complexity.ParameterBankPlacement
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram DFSVisit
open GIR.Complexity.ScheduledDFS

def bankPorts : Fin 32 ↪ Fin 1220 where
  toFun i := if i = 1 then 259 else if i = 2 then 264 else ⟨i.val+32,by omega⟩
  inj' := by decide

private theorem bankRange (j : Fin 32) :
    (bankPorts j).val < 256 ∨ bankPorts j = 259 ∨ bankPorts j = 264 := by
  fin_cases j <;> decide

def copyAmbient : Code := .call (StackRoutines.copyProgram 267 32 0 0 1)

def runBank : Code :=
  .call (ProgramLinking.liftProgram
    (compiled PhysicalScheduleBank.command 0 1) (registers 8 (by decide)) bankPorts)

def clearScale : Code := .call (StackRoutines.clearProgram 32 0 1)

def command : Code := .seq copyAmbient (.seq runBank clearScale)

/-- Copy the real binary input, invoke the bank, and clean the scratch.
No host-generated parameter word enters this command. The same witness
supplies both physical output widths. -/
theorem execution :
    ∃ K : Nat, ∀ n (d : Data),
      BinaryArithmetic.toNat (d.stacks 267) = n →
      (d.stacks 267).length ≤ n →
      d.stacks 259 = [] → d.stacks 264 = [] →
      (∀ i, i.val < 256 → d.stacks i = []) →
      ∃ t e M B, Eval command t d e ∧ t ≤ K*(n+5)^3 ∧
        e.stacks 259 = M ∧ e.stacks 264 = B ∧
        BinaryArithmetic.toNat M = scheduleThreshold n ∧
        BinaryArithmetic.toNat B = 4*BinaryArithmetic.toNat M^2 ∧
        M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 ∧
        (∀ i, i.val < 256 → e.stacks i = []) ∧
        (∀ i, 256 ≤ i.val → i ≠ 259 → i ≠ 264 → e.stacks i = d.stacks i) := by
  obtain ⟨K,hK⟩ := PhysicalScheduleBank.execution_widths
  refine ⟨3*K+20,?_⟩
  intro n d hn hw h259 h264 hlow
  let w := d.stacks 267
  let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 267 32 d.stacks⟩
  have hcopy : Eval copyAmbient (7*w.length+5) d a :=
    Eval.call _ (ListRegisterProgram.copy_run 267 32 0 0 1
      (by decide) (by decide) (by decide) (by decide) d.regs d.stacks (hlow 0 (by decide)))
  have ha32 : a.stacks 32 = w := by
    change StackRoutines.copyStacks 267 32 d.stacks 32 = w
    rw [StackRoutines.copyStacks_dst, hlow 32 (by decide), List.append_nil]
  have haframe (i : Fin 1220) (hi : i ≠ 32) : a.stacks i = d.stacks i :=
    StackRoutines.copyStacks_frame 267 32 i d.stacks hi
  let regs := registers 8 (by decide)
  let r := fun i => a.regs (regs i)
  have hproject : projectState regs bankPorts a =
      ParametersProgram.state r (PhysicalScheduleBank.inputWords w) := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext j
      fin_cases j <;> first
        | exact ha32
        | exact (haframe 259 (by decide)).trans h259
        | exact (haframe 264 (by decide)).trans h264
        | exact (haframe _ (by decide)).trans (hlow _ (by decide))
  obtain ⟨t,rf,s,M,B,hb,ht,hs,hm,hB,hsl,hml,hbl⟩ := hK n w r hn hw
  let out := ParametersProgram.state rf (SparseBudgetProgram.outputWords s M B)
  let b := embedState regs bankPorts a out
  have hrun : Eval runBank (t+1) a b :=
    eval_call_from_state (compiled PhysicalScheduleBank.command 0 1) regs bankPorts a
      regs.injective bankPorts.injective (by rw [hproject]; exact compiled_halt_trace hb 0 1)
  have hb32 : b.stacks 32 = s :=
    embedState_stack regs bankPorts a out bankPorts.injective 0
  have hb259 : b.stacks 259 = M :=
    embedState_stack regs bankPorts a out bankPorts.injective 1
  have hb264 : b.stacks 264 = B :=
    embedState_stack regs bankPorts a out bankPorts.injective 2
  have hbframe (i : Fin 1220) (hi : 256 ≤ i.val) (h1 : i ≠ 259) (h2 : i ≠ 264) :
      b.stacks i = d.stacks i := by
    have hnot : ¬ ∃ j, bankPorts j = i := by
      rintro ⟨j,rfl⟩
      rcases bankRange j with h | h | h
      · omega
      · exact h1 h
      · exact h2 h
    exact (embedState_stack_frame regs bankPorts a out i hnot).trans
      (haframe i (by intro h; subst i; omega))
  have hblow (i : Fin 1220) (hi : i.val < 256) (h32 : i ≠ 32) : b.stacks i = [] := by
    by_cases h : ∃ j, bankPorts j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show b.stacks (bankPorts j) = out.stacks j from
        embedState_stack regs bankPorts a out bankPorts.injective j]
      fin_cases j <;> first
        | exact False.elim (h32 rfl)
        | exact False.elim ((by decide : ¬ (259 : Fin 1220).val < 256) hi)
        | exact False.elim ((by decide : ¬ (264 : Fin 1220).val < 256) hi)
        | rfl
    · exact (embedState_stack_frame regs bankPorts a out i h).trans
        ((haframe i h32).trans (hlow i hi))
  let e : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 32 []⟩
  have hclear : Eval clearScale (2*s.length+3) b e := by
    have h := ListRegisterProgram.clear_run 32 0 1 b.regs b.stacks
    rw [hb32] at h
    exact Eval.call _ h
  have htime : 7*w.length+5+(t+1+(2*s.length+3)) ≤ (3*K+20)*(n+5)^3 := by
    have hpow : n+5 ≤ (n+5)^3 := Nat.le_self_pow (by decide) _
    rw [Nat.add_mul, show 3*K*(n+5)^3 = 3*(K*(n+5)^3) by ac_rfl]
    omega
  refine ⟨_,e,M,B,hcopy.seq (hrun.seq hclear),htime,?_,?_,hm,hB,?_,?_,?_,?_⟩
  · exact (Function.update_of_ne (by decide : (259 : Fin 1220) ≠ 32) [] b.stacks).trans hb259
  · exact (Function.update_of_ne (by decide : (264 : Fin 1220) ≠ 32) [] b.stacks).trans hb264
  · exact hml.trans (Nat.mul_le_mul_right _ (by omega))
  · exact hbl.trans (Nat.mul_le_mul_right _ (by omega))
  · intro i hi
    by_cases h : i = 32
    · subst i
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne h [] b.stacks).trans (hblow i hi h)
  · intro i hi h1 h2
    have h32 : i ≠ 32 := by intro h; subst i; omega
    exact (Function.update_of_ne h32 [] b.stacks).trans (hbframe i hi h1 h2)

#print axioms execution
end GIR.Complexity.ParameterBankPlacement
