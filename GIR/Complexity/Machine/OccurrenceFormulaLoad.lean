import GIR.Complexity.Machine.OccurrenceRows

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines

/-! Outer row-list traversal. The row-local reverse accumulator is restored
before being emitted as one record, including the empty-clause record.
The original-ID accumulator is retained across all row calls. -/
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
abbrev Data10 := StructuredProgram.State 3 10
abbrev Code10 := Cmd 3 10
def state10 (v p z : Bool) (src original marks numbered tmp row orig
    formula rowTmp rows : List Bool) : Data10 :=
  ⟨counterRegs v p z, fun j =>
    if j = 0 then src else if j = 1 then original else if j = 2 then marks else
    if j = 3 then numbered else if j = 4 then tmp else if j = 5 then row else
    if j = 6 then orig else if j = 7 then formula else if j = 8 then rowTmp else rows⟩

def lift10 {m : Nat} (c : Cmd 3 m) (input output : Fin m)
    (ports : Fin m ↪ Fin 10) : Code10 :=
  .call (ProgramLinking.liftProgram (compiled c input output)
    (id : Fin 3 → Fin 3) ports)

theorem lift10_eval {m t : Nat} {c : Cmd 3 m} {a b : StructuredProgram.State 3 m}
    (h : Eval c t a b) (input output : Fin m) (ports : Fin m ↪ Fin 10)
    (d e : Data10) (ha : projectState id ports d = a)
    (hb : embedState id ports d b = e) :
    Eval (lift10 c input output ports) (t+1) d e := by
  have htrace := compiled_halt_trace h input output
  rw [← ha] at htrace
  have he := eval_call_from_state (compiled c input output) id ports d
    Function.injective_id ports.injective htrace
  rw [hb] at he
  unfold lift10
  exact he

def rowPorts : Fin 7 ↪ Fin 10 := Fin.castLEEmb (by decide)
def reverseRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![5,2,8,4]
  inj' := by decide
def emitRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![8,2,9,4]
  inj' := by decide
def frameRowPorts : Fin 2 ↪ Fin 10 where
  toFun := ![7,8]
  inj' := by decide

def loadRow : Code10 :=
  .seq (.call (ProgramLinking.liftProgram ParserProgram.frameProgram
    parserRegs frameRowPorts)) (.call (transferProgram 8 0 0 1))

set_option maxHeartbeats 400000 in
theorem loadRow_eval (v p z : Bool)
    (bits tail marks orig rows : List Bool) :
    Eval loadRow (6*bits.length+4+(3*bits.length+3))
      (state10 v p z [] [] marks [] [] [false] orig (Encoding.frame bits++tail) [] rows)
      (state10 false false z bits [] marks [] [] [false] orig tail [] rows) := by
  let a := state10 v p z [] [] marks [] [] [false] orig (Encoding.frame bits++tail) [] rows
  let b := state10 false true z [] [] marks [] [] [false] orig tail bits.reverse rows
  let c : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true,ParserProgram.pair tail bits.reverse⟩
  let al : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair v p,ParserProgram.pair (Encoding.frame bits++tail) []⟩
  have ha : projectState parserRegs frameRowPorts a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have ht : Trace ParserProgram.frameProgram (6*bits.length+4)
      ((projectState parserRegs frameRowPorts a).withPC (some ParserProgram.frameProgram.entry))
      (c.withPC none) := by
    rw [ha]
    change Trace ParserProgram.frameProgram (6*bits.length+4)
      (ParserProgram.cfg (some 0) v p (Encoding.frame bits++tail) [])
      (ParserProgram.cfg none false true tail bits.reverse)
    have h := ParserProgram.frame_trace bits tail [] v p
    rw [List.append_nil] at h
    exact h
  have hb : embedState parserRegs frameRowPorts a c = b := by
    apply embedState_eq_of_ports _ _ _ _ _ parserRegs.injective frameRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
  have hf := eval_call_from_state ParserProgram.frameProgram parserRegs frameRowPorts a
    parserRegs.injective frameRowPorts.injective ht
  rw [hb] at hf
  let e := state10 false false z bits [] marks [] [] [false] orig tail [] rows
  have he : (⟨readRegs b.regs 0 1 none, transferStacks 8 0 b.stacks⟩ : Data10) = e := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> simp [b,e,state10,transferStacks]
  have hm : Eval (.call (transferProgram 8 0 0 1)) (3*bits.length+3) b
      ⟨readRegs b.regs 0 1 none, transferStacks 8 0 b.stacks⟩ := by
    have h := ListRegisterProgram.transfer_run (8 : Fin 10) 0 (0 : Fin 3) 1
      (by decide) (by decide) b.regs b.stacks
    apply Eval.call
    simpa only [show (b.stacks 8).length = bits.length by simp [b,state10]] using h
  rw [he] at hm
  unfold loadRow
  exact hf.seq hm

end GIR.Complexity.OccurrenceProducer
