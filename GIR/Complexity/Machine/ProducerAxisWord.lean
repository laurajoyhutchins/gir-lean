import GIR.Complexity.Machine.ProducerBatchLink
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! The mixed-radix controller represents an axis digit by a unary word
terminated by false. Preserve that actual cursor, copy and reverse it,
then change the leading delimiter to true. This yields the exact batch
axis word (axis+1 true bits) without decoding a Nat in the machine. -/
namespace GIR.Complexity.ProducerAxisWord
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState)
open ContractionBatch (Batch)

abbrev Data := State 3 4
abbrev Code := Cmd 3 4

def digitWord (axis : Nat) := List.replicate axis true ++ [false]
def copyDigit : Code := .call (StackRoutines.copyProgram 0 1 3 0 1)
def reverseDigit : Code := .call (StackRoutines.transferProgram 1 2 0 1)
def replaceDelimiter : Code :=
  .seq (.base (.atom (.pop 2 0 1)))
    (.seq (.base (.atom (.set 0 true))) (.base (.atom (.push 2 0))))
def command : Code := .seq copyDigit (.seq reverseDigit replaceDelimiter)

theorem copy_eval (word : List Bool) (v p flag : Bool) :
    Eval copyDigit (7*word.length+5)
      (filterState v p flag word [] [] [])
      (filterState false false flag word word [] []) := by
  let d := filterState v p flag word [] [] []
  have h := ListRegisterProgram.copy_run (r:=3) (s:=4) 0 1 3 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks rfl
  have he : (⟨readRegs d.regs 0 1 none,StackRoutines.copyStacks 0 1 d.stacks⟩ : Data) =
      filterState false false flag word word [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> simp [d,filterState,readRegs,SubexpPostfixControl.triple]
    · funext i; fin_cases i <;> simp [d,filterState,StackRoutines.copyStacks,SubexpPostfixControl.quadruple]
  change Eval copyDigit (7*word.length+5) d _
  rw [← he]
  exact .call _ h

theorem reverse_eval (word : List Bool) (flag : Bool) :
    Eval reverseDigit (3*word.length+3)
      (filterState false false flag word word [] [])
      (filterState false false flag word [] word.reverse []) := by
  let d := filterState false false flag word word [] []
  have h := ListRegisterProgram.transfer_run (r:=3) (s:=4) 1 2 0 1
    (by decide) (by decide) d.regs d.stacks
  have he : (⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 1 2 d.stacks⟩ : Data) =
      filterState false false flag word [] word.reverse [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> simp [d,filterState,readRegs,SubexpPostfixControl.triple]
    · funext i; fin_cases i <;> simp [d,filterState,StackRoutines.transferStacks,SubexpPostfixControl.quadruple]
  change Eval reverseDigit (3*word.length+3) d _
  rw [← he]
  exact .call _ h

theorem replace_eval (word tail : List Bool) (flag : Bool) :
    Eval replaceDelimiter 3
      (filterState false false flag word [] (false::tail) [])
      (filterState true true flag word [] (true::tail) []) := by
  let a := filterState false false flag word [] (false::tail) []
  let b := filterState false true flag word [] tail []
  let c := filterState true true flag word [] tail []
  have hpop : Eval (.base (.atom (.pop (2 : Fin 4) (0 : Fin 3) 1))) 1 a b := by
    apply Eval.base
    simpa [a,b,filterState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs] using
      StructuredProgram.Eval.atom (.pop (2 : Fin 4) (0 : Fin 3) 1) a
  have hset : Eval (.base (.atom (.set (0 : Fin 3) true))) 1 b c := by
    apply Eval.base
    simpa [b,c,filterState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,SubexpPostfixControl.triple] using
      StructuredProgram.Eval.atom (.set (0 : Fin 3) true) b
  have hpush : Eval (.base (.atom (.push (2 : Fin 4) (0 : Fin 3)))) 1 c
      (filterState true true flag word [] (true::tail) []) := by
    apply Eval.base
    simpa [c,filterState,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr] using
      StructuredProgram.Eval.atom (.push (2 : Fin 4) (0 : Fin 3)) c
  exact hpop.seq (hset.seq hpush)

theorem command_eval (axis : Nat) (v p flag : Bool) :
    Eval command (10*(axis+1)+11)
      (filterState v p flag (digitWord axis) [] [] [])
      (filterState true true flag (digitWord axis) [] (List.replicate (axis+1) true) []) := by
  have hc := copy_eval (digitWord axis) v p flag
  have hr := reverse_eval (digitWord axis) flag
  have hd : (digitWord axis).reverse = false::List.replicate axis true := by
    simp [digitWord]
  have hlen : (digitWord axis).length = axis+1 := by simp [digitWord]
  rw [hlen] at hc hr
  rw [hd] at hr
  have h := hc.seq (hr.seq (replace_eval (digitWord axis) (List.replicate axis true) flag))
  rw [show 7*(axis+1)+5+(3*(axis+1)+3+3) = 10*(axis+1)+11 by omega] at h
  simpa [command,List.replicate_succ] using h

/-- The exact writer archive required by ProducerBatchAppend, not an
alternative serialization. -/
theorem batch_axis_eval (b : Batch) (v p flag : Bool) :
    Eval command (10*(b.axis+1)+11)
      (filterState v p flag (digitWord b.axis) [] [] [])
      (filterState true true flag (digitWord b.axis) [] b.axisWord.reverse []) := by
  simpa [Batch.axisWord] using command_eval b.axis v p flag

#print axioms copy_eval
#print axioms reverse_eval
#print axioms replace_eval
#print axioms command_eval
#print axioms batch_axis_eval
end GIR.Complexity.ProducerAxisWord
