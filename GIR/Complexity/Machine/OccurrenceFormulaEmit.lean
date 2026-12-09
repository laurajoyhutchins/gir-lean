import GIR.Complexity.Machine.OccurrenceFormulaRun

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

def atom10 (a : StructuredProgram.Atom 3 10) : Code10 := .base (.atom a)
def seedRowTmp : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 8 0))
def reverseRow : Code10 := lift10 reverseRecordsCmd 0 2 reverseRowPorts
def emitRow : Code10 := lift10 emitWord 0 2 emitRowPorts
def seedRow : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 5 0))

theorem seedRowTmp_eval (p z : Bool) (marks row orig tail rows : List Bool) :
    Eval seedRowTmp 2
      (state10 false p z [] [] marks [] [] row orig tail [] rows)
      (state10 false p z [] [] marks [] [] row orig tail [false] rows) := by
  let a := state10 false p z [] [] marks [] [] row orig tail [] rows
  have hset : Eval (atom10 (.set 0 false)) 1 a a := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · rfl
  have hp : Eval (atom10 (.push 8 0)) 1 a
      (state10 false p z [] [] marks [] [] row orig tail [false] rows) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push (8 : Fin 10) (0 : Fin 3)) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  exact hset.seq hp

set_option maxHeartbeats 400000 in
theorem reverseRow_eval (records : List (List Bool)) (p z : Bool)
    (marks orig tail rows : List Bool) :
    ∃ t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records.reverse,
      Eval reverseRow t
        (state10 false p z [] [] marks [] [] (Encoding.encodeList id records.reverse)
          orig tail [false] rows)
        (state10 false true false [] [] marks [] [] [] orig tail
          (Encoding.encodeList id records) rows) := by
  obtain ⟨t,ht,h⟩ := reverseRecords_eval records.reverse [] [] marks false p z
  simp only [List.append_nil,List.reverse_reverse] at h
  refine ⟨t+1,by omega,?_⟩
  unfold reverseRow
  apply lift10_eval (c := reverseRecordsCmd) h 0 2 reverseRowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id reverseRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨0,rfl⟩)
      · rfl
      · rfl
      · exact False.elim (hj ⟨2,rfl⟩)
      · rfl

set_option maxHeartbeats 400000 in
theorem emitRow_eval (word marks orig tail rows : List Bool) :
    Eval emitRow (3*word.length+3+(5*word.length+7)+1)
      (state10 false true false [] [] marks [] [] [] orig tail word rows)
      (state10 true false false [] [] marks [] [] [] orig tail []
        (true::(Encoding.frame word++rows))) := by
  unfold emitRow
  apply lift10_eval (c := emitWord) (emitWord_eval word marks rows false true false) 0 2 emitRowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id emitRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨3,rfl⟩)
      · rfl
      · rfl
      · rfl
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)

theorem seedRow_eval (marks orig tail rows : List Bool) :
    Eval seedRow 2
      (state10 true false false [] [] marks [] [] [] orig tail [] rows)
      (state10 false false false [] [] marks [] [] [false] orig tail [] rows) := by
  let a := state10 true false false [] [] marks [] [] [] orig tail [] rows
  let b := state10 false false false [] [] marks [] [] [] orig tail [] rows
  have hs : Eval (atom10 (.set 0 false)) 1 a b := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · rfl
  have hp : Eval (atom10 (.push 5 0)) 1 b
      (state10 false false false [] [] marks [] [] [false] orig tail [] rows) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push (5 : Fin 10) (0 : Fin 3)) b
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  exact hs.seq hp

end GIR.Complexity.OccurrenceProducer
