import GIR.Complexity.Machine.OccurrenceNumbering

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines

/-! Complete literal-list traversal. Two reversed record accumulators retain
the replacement row and all original IDs; record reversal is the existing
normalizer's operation. Empty rows consume their terminator and emit no
literal records. -/
open SubexpNormalizeProgram (filterState emitRecordProgram emitRecord_trace)

def emitWord : Cmd 3 4 :=
  .seq (.call (transferProgram 0 3 0 1)) (.call emitRecordProgram)

theorem emitWord_eval (word work acc : List Bool) (v p z : Bool) :
    Eval emitWord (3*word.length+3+(5*word.length+7))
      (filterState v p z word work acc [])
      (filterState true false z [] work (true::(Encoding.frame word++acc)) []) := by
  let a := filterState v p z word work acc []
  let b := filterState false false z [] work acc word.reverse
  have h := ListRegisterProgram.transfer_run (0 : Fin 4) 3 (0 : Fin 3) 1
    (by decide) (by decide) a.regs a.stacks
  have he : (⟨readRegs a.regs 0 1 none, transferStacks 0 3 a.stacks⟩ :
      StructuredProgram.State 3 4) = b := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> simp [a,b,filterState,transferStacks]
  have hmove : Eval (.call (transferProgram 0 3 0 1)) (3*word.length+3) a
      ⟨readRegs a.regs 0 1 none, transferStacks 0 3 a.stacks⟩ :=
    Eval.call _ h
  rw [he] at hmove
  exact hmove.seq (.call _ (emitRecord_trace word [] work acc false false z))

def rowState (v p z : Bool) (src original marks numbered tmp row orig : List Bool) :
    StructuredProgram.State 3 7 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp,row,orig]⟩

private def numberStack : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
private def numberedEmitStack : Fin 4 ↪ Fin 7 where
  toFun := ![3,2,5,4]
  inj' := by decide
def originalEmitStack : Fin 4 ↪ Fin 7 where
  toFun := ![1,2,6,4]
  inj' := by decide

private def readNumberedAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled readNumberedLiteral 0 3)
    (id : Fin 3 → Fin 3) numberStack)
private def emitNumberedAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled emitWord 0 2)
    (id : Fin 3 → Fin 3) numberedEmitStack)
def emitOriginalAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled emitWord 0 2)
    (id : Fin 3 → Fin 3) originalEmitStack)

/-- Both physical records are emitted before proceeding to the next
literal. No intermediate semantic list of occurrences is supplied. -/
def visitLiteral : Cmd 3 7 :=
  .seq readNumberedAt (.seq emitNumberedAt emitOriginalAt)

theorem readNumberedAt_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (v p z : Bool) (rest row orig : List Bool) :
    ∃ t ≤ 9*(Encoding.encodeNat (Encoding.literalCode l)).length +
        7*l.variable.val+14*i+31,
      Eval readNumberedAt t
        (rowState v p z (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l))++rest)
          [] (List.replicate (2*i) true) [] [] row orig)
        (rowState true false l.positive rest (Encoding.encodeNat l.variable.val)
          (List.replicate (2*(i+1)) true)
          (Encoding.encodeNat (2*i+if l.positive then 1 else 0)) [] row orig) := by
  let src := Encoding.frame (Encoding.encodeNat (Encoding.literalCode l))++rest
  let marks := List.replicate (2*i) true
  let marks' := List.replicate (2*(i+1)) true
  let original := Encoding.encodeNat l.variable.val
  let word := Encoding.encodeNat (2*i+if l.positive then 1 else 0)
  let a := rowState v p z src [] marks [] [] row orig
  let b := rowState true false l.positive rest original marks' word [] row orig
  let al := numberState v p z src [] marks [] []
  let bl := numberState true false l.positive rest original marks' word []
  have ha : projectState id numberStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id numberStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id numberStack.injective
    · intro j; rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨4,rfl⟩)
      · rfl
      · rfl
  obtain ⟨t,ht,h⟩ := readNumberedLiteral_eval l i v p z rest
  have htrace := compiled_halt_trace h 0 3
  change Trace (compiled readNumberedLiteral 0 3) _
    (al.withPC (some (compiled readNumberedLiteral 0 3).entry)) (bl.withPC none) at htrace
  rw [← ha] at htrace
  have he := eval_call_from_state (compiled readNumberedLiteral 0 3)
    id numberStack a Function.injective_id numberStack.injective htrace
  rw [hb] at he
  exact ⟨t+1,by omega,he⟩

theorem emitNumberedAt_eval (src original marks word row orig : List Bool)
    (v p z : Bool) :
    Eval emitNumberedAt (3*word.length+3+(5*word.length+7)+1)
      (rowState v p z src original marks word [] row orig)
      (rowState true false z src original marks [] []
        (true::(Encoding.frame word++row)) orig) := by
  let a := rowState v p z src original marks word [] row orig
  let b := rowState true false z src original marks [] []
    (true::(Encoding.frame word++row)) orig
  let al := filterState v p z word marks row []
  let bl := filterState true false z [] marks (true::(Encoding.frame word++row)) []
  have ha : projectState id numberedEmitStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id numberedEmitStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id numberedEmitStack.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)
      · rfl
  have hlocal : Eval emitWord (3*word.length+3+(5*word.length+7))
      (projectState id numberedEmitStack a) bl := by
    rw [ha]
    exact emitWord_eval word marks row v p z
  have he := eval_liftCommand_from_state emitWord 0 2 id numberedEmitStack a
    Function.injective_id numberedEmitStack.injective hlocal
  rw [hb] at he
  exact he

#print axioms readNumberedAt_eval
#print axioms emitNumberedAt_eval
end GIR.Complexity.OccurrenceProducer
