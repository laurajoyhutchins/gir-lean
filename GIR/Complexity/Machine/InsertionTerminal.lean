import GIR.Complexity.Machine.InsertionReplacement
import GIR.Complexity.Machine.InsertionRecordSplice

/-! P07 terminal bridge. The already qualified splice is lifted directly
into the insertion workspace. The reversed inspected prefix (10),
canonical replacement magnitude (13), unread suffix (0), and reversed
replacement payload (22) are precisely the ports produced by the other
P07 components. No extra serialization or transfer is performed. -/
namespace GIR.Complexity.InsertionTerminal
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState)
open InsertionCoefficientRouting (Data Code)

def regs : Fin 3 → Fin 32 := ![29,30,4]
def ports : Fin 4 → Fin 24 := ![10,13,0,22]
theorem regs_inj : Function.Injective regs := by decide
theorem ports_inj : Function.Injective ports := by decide
def command : Code := liftCommand InsertionRecordSplice.command 0 2 regs ports

theorem command_eval (m : Nat) (inspected suffix : List (List Bool))
    (replacement : List Bool) (d : Data)
    (h10 : d.stacks 10 = encodeRecords inspected)
    (h13 : d.stacks 13 = binaryNat m)
    (h0 : d.stacks 0 = encodeRecords suffix)
    (h22 : d.stacks 22 = replacement.reverse) :
    ∃ t out, Eval command t d out ∧
      t ≤ 10*(encodeRecords inspected).length+5*replacement.length+17 ∧
      out.stacks 0 = encodeRecords (InsertionRecordSplice.splice m inspected replacement suffix) ∧
      out.stacks 10 = [] ∧ out.stacks 22 = [] ∧
      out.stacks 13 = d.stacks 13 ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 10 → i ≠ 22 → out.stacks i = d.stacks i) := by
  let a := filterState (d.regs 29) (d.regs 30) (d.regs 4)
    (encodeRecords inspected) (binaryNat m) (encodeRecords suffix) replacement.reverse
  let b := filterState false true false [] (binaryNat m)
    (encodeRecords (InsertionRecordSplice.splice m inspected replacement suffix)) []
  have ha : projectState regs ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [a,filterState,projectState,regs]
    · funext i
      fin_cases i <;> simp [a,filterState,projectState,ports,h10,h13,h0,h22]
  obtain ⟨t,ht,hr⟩ := InsertionRecordSplice.command_eval m inspected suffix
    replacement [] (d.regs 29) (d.regs 30) (d.regs 4)
  rw [List.append_nil] at hr
  change Eval InsertionRecordSplice.command t a b at hr
  rw [← ha] at hr
  let out := embedState regs ports d b
  have he := eval_liftCommand_from_state InsertionRecordSplice.command 0 2
    regs ports d regs_inj ports_inj hr
  have ho0 : out.stacks 0 =
      encodeRecords (InsertionRecordSplice.splice m inspected replacement suffix) :=
    embedState_stack regs ports d b ports_inj 2
  have ho10 : out.stacks 10 = [] :=
    embedState_stack regs ports d b ports_inj 0
  have ho22 : out.stacks 22 = [] :=
    embedState_stack regs ports d b ports_inj 3
  have ho13 : out.stacks 13 = d.stacks 13 :=
    (embedState_stack regs ports d b ports_inj 1).trans h13.symm
  refine ⟨t+1,out,he,by omega,ho0,ho10,ho22,ho13,?_⟩
  intro i h0' h10' h22'
  by_cases h13' : i = 13
  · subst i
    exact ho13
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  fin_cases j
  · exact h10' hj.symm
  · exact h13' hj.symm
  · exact h0' hj.symm
  · exact h22' hj.symm

#print axioms command_eval
end GIR.Complexity.InsertionTerminal
