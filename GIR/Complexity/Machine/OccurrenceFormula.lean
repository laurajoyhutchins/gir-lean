import GIR.Complexity.Machine.OccurrenceRows

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines

/-! Outer row-list traversal. The row-local reverse accumulator is restored
before being emitted as one record, including the empty-clause record.
The original-ID accumulator is retained across all row calls. -/
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
private abbrev Data10 := StructuredProgram.State 3 10
private abbrev Code10 := Cmd 3 10
def state10 (v p z : Bool) (src original marks numbered tmp row orig
    formula rowTmp rows : List Bool) : Data10 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp,row,orig,formula,rowTmp,rows]⟩

private def lift10 {m : Nat} (c : Cmd 3 m) (input output : Fin m)
    (ports : Fin m ↪ Fin 10) : Code10 :=
  .call (ProgramLinking.liftProgram (compiled c input output)
    (id : Fin 3 → Fin 3) ports)

private theorem lift10_eval {m t : Nat} {c : Cmd 3 m} {a b : StructuredProgram.State 3 m}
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

private def rowPorts : Fin 7 ↪ Fin 10 := Fin.castLEEmb (by decide)
private def reverseRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![5,2,8,4]
  inj' := by decide
private def emitRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![8,2,9,4]
  inj' := by decide
private def frameRowPorts : Fin 2 ↪ Fin 10 where
  toFun := ![7,8]
  inj' := by decide

private def loadRow : Code10 :=
  .seq (.call (ProgramLinking.liftProgram ParserProgram.frameProgram
    parserRegs frameRowPorts)) (.call (transferProgram 8 0 0 1))

set_option maxHeartbeats 400000 in
private theorem loadRow_eval (v p z : Bool)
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

private def runRowAt : Code10 := lift10 visitRow 0 5 rowPorts
set_option maxHeartbeats 400000 in
private theorem runRowAt_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (z : Bool) (orig : List (List Bool)) (tail rows : List Bool) :
    ∃ t z', t ≤ rowCost ls i+1 ∧
      Eval runRowAt t
        (state10 false false z (Encoding.encodeList rawWord ls) []
          (List.replicate (2*i) true) [] [] [false] (Encoding.encodeList id orig) tail [] rows)
        (state10 false true z' [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] (Encoding.encodeList id (numberedWords ls i).reverse)
          (Encoding.encodeList id ((ls.map originalWord).reverse++orig)) tail [] rows) := by
  obtain ⟨t,z',ht,h⟩ := visitRow_eval ls i false false z [] [] orig
  simp only [List.append_nil] at h
  refine ⟨t+1,z',by omega,?_⟩
  unfold runRowAt
  apply lift10_eval (c := visitRow) h 0 5 rowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id rowPorts.injective
    · intro j; rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj; fin_cases j <;> first
      | rfl
      | exact False.elim (hj ⟨0,rfl⟩)
      | exact False.elim (hj ⟨1,rfl⟩)
      | exact False.elim (hj ⟨2,rfl⟩)
      | exact False.elim (hj ⟨3,rfl⟩)
      | exact False.elim (hj ⟨4,rfl⟩)
      | exact False.elim (hj ⟨5,rfl⟩)
      | exact False.elim (hj ⟨6,rfl⟩)

private def atom10 (a : StructuredProgram.Atom 3 10) : Code10 := .base (.atom a)
private def seedRowTmp : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 8 0))
private def reverseRow : Code10 := lift10 reverseRecordsCmd 0 2 reverseRowPorts
private def emitRow : Code10 := lift10 emitWord 0 2 emitRowPorts
private def seedRow : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 5 0))

private theorem seedRowTmp_eval (p z : Bool) (marks row orig tail rows : List Bool) :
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
private theorem reverseRow_eval (records : List (List Bool)) (p z : Bool)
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
private theorem emitRow_eval (word marks orig tail rows : List Bool) :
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

private theorem seedRow_eval (marks orig tail rows : List Bool) :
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

def visitFormulaRow : Code10 :=
  .seq loadRow (.seq runRowAt (.seq seedRowTmp (.seq reverseRow (.seq emitRow seedRow))))

def rawRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) : List Bool :=
  Encoding.encodeList rawWord ls
def numberedRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : List Bool :=
  Encoding.encodeList id (numberedWords ls i)

def formulaRowCost {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : Nat :=
  9*(rawRow ls).length+7+(rowCost ls i+1)+2+
    (4+RecordPrograms.budget (fun bits => 5*bits.length+12) (numberedWords ls i).reverse)+
    (8*(numberedRow ls i).length+11)+2

set_option maxHeartbeats 400000 in
/-- Measured complete row service including physical frame parsing, the
literal loop, restoration of its output order, and emission of the row.
Even an empty row becomes one genuine record in the outer accumulator. -/
theorem visitFormulaRow_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (v p z : Bool) (orig rows : List (List Bool)) (tail : List Bool) :
    ∃ t ≤ formulaRowCost ls i,
      Eval visitFormulaRow t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.frame (rawRow ls)++tail) []
          (Encoding.encodeList id rows))
        (state10 false false false [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] [false] (Encoding.encodeList id ((ls.map originalWord).reverse++orig))
          tail [] (Encoding.encodeList id (numberedRow ls i::rows))) := by
  let marks := List.replicate (2*(i+ls.length)) true
  let os := Encoding.encodeList id ((ls.map originalWord).reverse++orig)
  let rs := Encoding.encodeList id rows
  have hl := loadRow_eval v p z (rawRow ls) tail (List.replicate (2*i) true)
    (Encoding.encodeList id orig) rs
  obtain ⟨tr,z',htr,hr⟩ := runRowAt_eval ls i z orig tail rs
  have hs := seedRowTmp_eval true z' marks
    (Encoding.encodeList id (numberedWords ls i).reverse) os tail rs
  obtain ⟨tv,htv,hv⟩ := reverseRow_eval (numberedWords ls i) true z' marks os tail rs
  have he := emitRow_eval (numberedRow ls i) marks os tail rs
  have hf := seedRow_eval marks os tail (true::(Encoding.frame (numberedRow ls i)++rs))
  unfold visitFormulaRow
  refine ⟨_,?_,hl.seq (hr.seq (hs.seq (hv.seq (he.seq hf))))⟩
  unfold formulaRowCost
  omega

#print axioms visitFormulaRow_eval


private def popFormulaTag : Code10 := atom10 (.pop 7 0 1)

private theorem popFormulaTag_eval (tag v p z : Bool)
    (marks orig tail rows : List Bool) :
    Eval popFormulaTag 1
      (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
      (state10 tag true z [] [] marks [] [] [false] orig tail [] rows) := by
  apply Eval.base
  have h := StructuredProgram.Eval.atom (.pop (7 : Fin 10) (0 : Fin 3) 1)
    (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

def formulaLoop : Code10 := .while 0 (.seq visitFormulaRow popFormulaTag)
def visitFormula : Code10 := .seq popFormulaTag formulaLoop

def numberedRows {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → List (List Bool)
  | [],_ => []
  | row::rest,i => numberedRow row i :: numberedRows rest (i+row.length)

def formulaCost {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → Nat
  | [],_ => 2
  | row::rest,i => formulaRowCost row i + formulaCost rest (i+row.length)+2

private def formulaCursor {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (suffix : List Bool) : List Bool :=
  match F with
  | [] => suffix
  | row::rest => Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix

private theorem formulaLoop_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t+1 ≤ formulaCost F i ∧
      Eval formulaLoop t
        (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  induction F generalizing i z orig rows with
  | nil => exact ⟨1,z,by simp [formulaCost],Eval.while_false rfl⟩
  | cons row F ih =>
    let tail := Encoding.encodeList rawRow F++suffix
    let os := (row.map originalWord).reverse++orig
    let rs := numberedRow row i::rows
    obtain ⟨t,ht,hrow⟩ := visitFormulaRow_eval row i true true z orig rows tail
    have hpop : Eval popFormulaTag 1
        (state10 false false false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) tail [] (Encoding.encodeList id rs))
        (state10 (!F.isEmpty) true false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) (formulaCursor F suffix) [] (Encoding.encodeList id rs)) := by
      cases F with
      | nil => exact popFormulaTag_eval false false false false _ _ suffix _
      | cons r rest =>
        simpa only [tail,formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
          List.cons_append,List.append_assoc] using
          popFormulaTag_eval true false false false _ _
            (Encoding.frame (rawRow r)++Encoding.encodeList rawRow rest++suffix) _
    obtain ⟨u,z',hu,hloop⟩ := ih (i+row.length) false os rs
    have h := Eval.while_true (test := (0 : Fin 3)) rfl (hrow.seq hpop) hloop
    refine ⟨t+1+u+1,z',?_,?_⟩
    · simp only [formulaCost] at *; omega
    · simpa only [formulaLoop,formulaCursor,List.isEmpty_cons,Bool.not_false,numberedRows,
        List.flatten_cons,List.length_append,List.map_append,List.reverse_append,
        List.reverse_cons,List.append_assoc,List.singleton_append,os,rs,tail,Nat.add_assoc] using h

/-- Traverse the actual nested body word. All original rows, including
empty ones, are emitted in reverse record order; the original ID list
uses precisely the same occurrence order. The later group scan and
final reversal consume these physical outputs. -/
theorem visitFormula_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (v p z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t ≤ formulaCost F i ∧
      Eval visitFormula t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
          (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  have hpop : Eval popFormulaTag 1
      (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
        (Encoding.encodeList id rows))
      (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows)) := by
    cases F with
    | nil => exact popFormulaTag_eval false v p z _ _ suffix _
    | cons row rest =>
      simpa only [formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
        List.cons_append,List.append_assoc] using
        popFormulaTag_eval true v p z _ _
          (Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix) _
  obtain ⟨t,z',ht,h⟩ := formulaLoop_eval F i z suffix orig rows
  exact ⟨1+t,z',by omega,hpop.seq h⟩

#print axioms visitFormula_eval

end GIR.Complexity.OccurrenceProducer
