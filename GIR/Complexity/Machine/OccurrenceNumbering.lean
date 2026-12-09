import GIR.Complexity.Machine.OccurrenceLiteral

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines

/-! The numbering step shares the raw literal representation. Stack 2
contains twice the current occurrence index in unary (without a terminator).
The signed replacement word goes to stack 3; stack 1 retains the original
variable, so later group construction does not need to decode the source twice. -/
open StackRoutines

def numberState (v p z : Bool) (src original marks numbered tmp : List Bool) :
    StructuredProgram.State 3 5 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp]⟩

private def atom (a : StructuredProgram.Atom 3 5) : Cmd 3 5 := .base (.atom a)

def seedNumber : Cmd 3 5 :=
  .seq (atom (.set 0 false))
    (.seq (atom (.push 3 0))
      (.ite 2 (atom (.push 3 2)) (.base .skip)))

def copyNumber : Cmd 3 5 :=
  .call (copyProgram 2 3 4 0 1)

def advanceNumber : Cmd 3 5 :=
  .seq (atom (.set 0 true))
    (.seq (atom (.push 2 0)) (atom (.push 2 0)))

def numberLiteral : Cmd 3 5 :=
  .seq seedNumber (.seq copyNumber advanceNumber)

private theorem seed_eval (v p z : Bool) (src original marks : List Bool) :
    Eval seedNumber (2 + (if z then 2 else 1))
      (numberState v p z src original marks [] [])
      (numberState false p z src original marks (Encoding.encodeNat (if z then 1 else 0)) []) := by
  let a := numberState v p z src original marks [] []
  let b := numberState false p z src original marks [] []
  let c := numberState false p z src original marks [false] []
  have hset : Eval (atom (.set 0 false)) 1 a b := by
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    change Eval (.base _) _ _ _
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · rfl
  have hpush : Eval (atom (.push 3 0)) 1 b c := by
    have h := StructuredProgram.Eval.atom (.push (3 : Fin 5) (0 : Fin 3)) b
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  cases z
  · exact hset.seq (hpush.seq (Eval.ite_false rfl (.base (.skip _))))
  · have hp : Eval (atom (.push 3 2)) 1 c
        (numberState false p true src original marks [true,false] []) := by
      have h := StructuredProgram.Eval.atom (.push (3 : Fin 5) (2 : Fin 3)) c
      apply Eval.base
      convert h using 1
      apply congrArg₂ StructuredProgram.State.mk
      · rfl
      · funext i; fin_cases i <;> rfl
    exact hset.seq (hpush.seq (Eval.ite_true rfl hp))

private theorem copy_eval (p z : Bool) (src original marks word : List Bool) :
    Eval copyNumber (7*marks.length+5)
      (numberState false p z src original marks word [])
      (numberState false false z src original marks (marks++word) []) := by
  let a := numberState false p z src original marks word []
  have h := ListRegisterProgram.copy_run (2 : Fin 5) 3 4 (0 : Fin 3) 1
    (by decide) (by decide) (by decide) (by decide) a.regs a.stacks (by rfl)
  have he : (⟨readRegs a.regs 0 1 none, copyStacks 2 3 a.stacks⟩ :
      StructuredProgram.State 3 5) =
      numberState false false z src original marks (marks++word) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have hc : Eval copyNumber (7*marks.length+5) a
      ⟨readRegs a.regs 0 1 none, copyStacks 2 3 a.stacks⟩ :=
    Eval.call _ h
  rw [he] at hc
  exact hc

private theorem advance_eval (z : Bool) (src original marks word : List Bool) :
    Eval advanceNumber 3
      (numberState false false z src original marks word [])
      (numberState true false z src original (true::true::marks) word []) := by
  let a := numberState false false z src original marks word []
  let b := numberState true false z src original marks word []
  let c := numberState true false z src original (true::marks) word []
  have hset : Eval (atom (.set 0 true)) 1 a b := by
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) true) a
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · rfl
  have hpush (ms : List Bool) : Eval (atom (.push 2 0)) 1
      (numberState true false z src original ms word [])
      (numberState true false z src original (true::ms) word []) := by
    have h := StructuredProgram.Eval.atom (.push (2 : Fin 5) (0 : Fin 3))
      (numberState true false z src original ms word [])
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  exact hset.seq ((hpush marks).seq (hpush (true::marks)))

/-- The actual numbering step emits the signed literal for the current
occurrence index, advances that index once, and preserves both the original
identifier and unread source. No runtime arithmetic oracle. -/
theorem numberLiteral_eval (i : Nat) (v p z : Bool) (src original : List Bool) :
    ∃ t ≤ 14*i+12, Eval numberLiteral t
      (numberState v p z src original (List.replicate (2*i) true) [] [])
      (numberState true false z src original (List.replicate (2*(i+1)) true)
        (Encoding.encodeNat (2*i+if z then 1 else 0)) []) := by
  let ms := List.replicate (2*i) true
  let word := Encoding.encodeNat (if z then 1 else 0)
  have h := (seed_eval v p z src original ms).seq
    ((copy_eval p z src original ms word).seq (advance_eval z src original ms (ms++word)))
  have hms : true::true::ms = List.replicate (2*(i+1)) true := by
    rw [show 2*(i+1)=2+2*i by omega]
    simp only [List.replicate_add] <;> rfl
  have hw : ms++word = Encoding.encodeNat (2*i+if z then 1 else 0) := by
    simp only [ms,word,Encoding.encodeNat,List.replicate_add,List.append_assoc]
  rw [hms,hw] at h
  refine ⟨_,?_,h⟩
  simp only [ms,List.length_replicate]
  cases z <;> simp <;> omega

#print axioms numberLiteral_eval


/-- The decoder is called with the retained numbering counter outside
its footprint. The compiled read command is fixed independently of the
input dimension and occurrence number. -/
private def readStack : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)

def readNumberedLiteral : Cmd 3 5 :=
  .seq (.call (ProgramLinking.liftProgram (compiled readLiteral 0 1)
    (id : Fin 3 → Fin 3) readStack)) numberLiteral

/-- Actual source field to numbered literal, on one machine execution.
The unchanged original identifier is available for grouping. -/
theorem readNumberedLiteral_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (v p z : Bool) (rest : List Bool) :
    ∃ t ≤ 9*(Encoding.encodeNat (Encoding.literalCode l)).length +
        7*l.variable.val + 14*i + 30,
      Eval readNumberedLiteral t
        (numberState v p z
          (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l)) ++ rest)
          [] (List.replicate (2*i) true) [] [])
        (numberState true false l.positive rest
          (Encoding.encodeNat l.variable.val) (List.replicate (2*(i+1)) true)
          (Encoding.encodeNat (2*i+if l.positive then 1 else 0)) []) := by
  let bits := Encoding.encodeNat (Encoding.literalCode l)
  let marks := List.replicate (2*i) true
  let a := numberState v p z (Encoding.frame bits ++ rest) [] marks [] []
  let b := numberState false true l.positive rest
    (Encoding.encodeNat l.variable.val) marks [] []
  let al := literalState v p z (Encoding.frame bits ++ rest) []
  let bl := literalState false true l.positive rest (Encoding.encodeNat l.variable.val)
  have ha : projectState id readStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id readStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id readStack.injective
    · intro j; rfl
    · intro j hj
      exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · rfl
      · rfl
  have hread := compiled_halt_trace (readLiteral_eval l v p z rest) 0 1
  change Trace (compiled readLiteral 0 1) _
    (al.withPC (some (compiled readLiteral 0 1).entry)) (bl.withPC none) at hread
  rw [← ha] at hread
  have hfirst := eval_call_from_state (compiled readLiteral 0 1)
    id readStack a Function.injective_id readStack.injective hread
  rw [hb] at hfirst
  obtain ⟨t,ht,hn⟩ := numberLiteral_eval i false true l.positive rest
    (Encoding.encodeNat l.variable.val)
  refine ⟨_,?_,hfirst.seq hn⟩
  cases hsign : l.positive <;> simp only [hsign, Bool.false_eq_true, if_false, if_true] <;> omega

#print axioms readNumberedLiteral_eval

end GIR.Complexity.OccurrenceProducer
