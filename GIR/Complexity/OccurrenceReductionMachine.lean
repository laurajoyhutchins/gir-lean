import GIR.Complexity.OccurrenceProducer
import GIR.Complexity.OccurrenceGroupProducer

/-! Actual fixed instruction table for the occurrence-reduction producer.
All source parsing, copies, group scans, cycle-row writing, marker emission,
and order restoration are machine commands. The full end-to-end resource
and refinement theorem is a separate obligation; the smoke runner is not
used by this command. -/
namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines

abbrev Data := StructuredProgram.State 12 32
abbrev Code := Cmd 12 32

private def atom (a : StructuredProgram.Atom 12 32) : Code := .base (.atom a)
private def sequence : List Code → Code
  | [] => .base .skip
  | c::cs => .seq c (sequence cs)

private def clear (port : Fin 32) : Code := .call (clearProgram port 0 1)
private def copy (src dst tmp : Fin 32) : Code := .call (copyProgram src dst tmp 0 1)
private def move (src dst : Fin 32) : Code := .call (transferProgram src dst 0 1)
private def seed (port : Fin 32) : Code :=
  sequence [atom (.set 0 false), atom (.push port 0)]
private def mark (port : Fin 32) : Code :=
  sequence [atom (.set 0 true), atom (.push port 0)]

private def regs (r : Nat) (h : r ≤ 12) : Fin r ↪ Fin 12 := Fin.castLEEmb h
private def rowPorts : Fin 10 ↪ Fin 32 := Fin.castLEEmb (by decide)
private def groupPorts : Fin 8 ↪ Fin 32 where
  toFun := ![13,14,15,16,17,18,19,20]
  inj' := by decide

private def originalsReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![6,2,10,4]
  inj' := by decide
private def groupReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![19,2,21,17]
  inj' := by decide
private def rowsReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![9,2,31,17]
  inj' := by decide

private def reverseRecordsAt (ports : Fin 4 ↪ Fin 32) : Code :=
  .call (ProgramLinking.liftProgram SubexpNormalizeProgram.reverseRecordsProgram
    (regs 3 (by decide)) ports)

private def rowProducer : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceProducer.visitFormula 7 9)
    (regs 3 (by decide)) rowPorts)
private def groupProducer : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceGroupProducer.scan 0 6)
    (regs 8 (by decide)) groupPorts)

/-- Input group record is a negative literal code. Restore its orientation
onto the designated empty stack, using the parser's reversed payload. -/
private def groupFieldPorts : Fin 2 ↪ Fin 32 where
  toFun := ![21,23]
  inj' := by decide
private def readGroupField (dst : Fin 32) : Code :=
  sequence [.call (ProgramLinking.liftProgram ParserProgram.frameProgram
    (regs 2 (by decide)) groupFieldPorts), move 23 dst]

private def literalRowPorts : Fin 4 ↪ Fin 32 where
  toFun := ![27,30,28,29]
  inj' := by decide
private def rowRecordPorts : Fin 4 ↪ Fin 32 where
  toFun := ![28,30,9,29]
  inj' := by decide
private def emitAt (ports : Fin 4 ↪ Fin 32) : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceProducer.emitWord 0 2)
    (regs 3 (by decide)) ports)

/-- Emit one implication (left false, right true). Both input words are
negative-code unary fields; pushing one true bit changes only the
right polarity. The two literal records are prepended in reverse
construction order so the completed row has the required order. -/
def emitEdge (left right : Fin 32) : Code :=
  sequence [seed 28, copy right 27 29, mark 27, emitAt literalRowPorts,
    copy left 27 29, emitAt literalRowPorts, emitAt rowRecordPorts]

private def nextGroupTag : Code := atom (.pop 21 10 1)
private def cycleBody : Code :=
  sequence [readGroupField 26, emitEdge 25 26,
    clear 25, copy 26 25 29, clear 26, atom (.set 11 true), nextGroupTag]

/-- The first selected occurrence contributes one used-variable mark.
A singleton emits no implication. Subsequent occurrences emit path
edges; only a non-singleton emits the closing edge back to the first.
The group list is forward-ordered before this service begins. -/
def emitGroup : Code :=
  sequence [atom (.set 11 false), nextGroupTag,
    .ite 10
      (sequence [mark 22, readGroupField 24, copy 24 25 29,
        nextGroupTag, .while 10 cycleBody,
        .ite 11 (emitEdge 25 24) (.base .skip), clear 24, clear 25])
      (.base .skip)]

private def nextVariableTag : Code := atom (.pop 11 8 9)

/-- Each variable query is generated from the previous one on stack 12.
The original-ID list on stack 10 is copied and scanned afresh. No
group, advice, graph, or used-variable marker is supplied by a caller. -/
def visitVariable : Code :=
  sequence [copy 10 13 17, copy 12 17 29, move 17 15,
    seed 18, seed 19, groupProducer, clear 15, clear 18,
    seed 21, reverseRecordsAt groupReversePorts, emitGroup,
    mark 12, nextVariableTag]

/-- Raw input: stack 7 contains the existing nested raw CNF body word,
stack 11 contains a copy of the original unary ambient dimension, all
other stacks empty. Output: stack 31 contains the numbered original rows
and implication cycles, stack 22 the terminated unary used-marker word,
stack 2 twice the occurrence count in unary, and stack 10 the original IDs
in source order. No data-dependent code generation occurs. -/
def command : Code :=
  sequence [seed 5, seed 6, seed 9, rowProducer,
    seed 10, reverseRecordsAt originalsReversePorts,
    seed 12, seed 22, nextVariableTag, .while 8 visitVariable,
    seed 31, reverseRecordsAt rowsReversePorts, clear 5, clear 12]

def program := compiled command 7 31

def inputState (n : Nat) (body : List Bool) : Data :=
  ⟨fun _ => false, fun i => if i = 7 then body else
    if i = 11 then Encoding.encodeNat n else []⟩

/-- Bounded diagnostic replay of the actual compiled instruction table.
Fuel is only a test harness input, never an instruction or runtime oracle
of the producer. -/
def replay (fuel : Nat) (c : Cfg 12 32 (size command+1)) :
    Option (Cfg 12 32 (size command+1)) :=
  if c.pc.isNone then some c else
    match fuel with
    | 0 => none
    | k+1 => (step program c).bind (replay k)

def runFixture (fuel n : Nat) (rows : List (List Nat)) :
    Option (List Bool × List Bool × List Bool × List Bool) := do
  let body := Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) rows
  let e ← replay fuel ((inputState n body).withPC (some program.entry))
  pure (e.stacks 31,e.stacks 22,e.stacks 2,e.stacks 10)


/-! Measured cycle-row emission. Use a single exact physical frame
writer contract, rather than introducing a second serialization model. -/
open SubexpNormalizeProgram (filterState)

private def pushed (d : Data) (port : Fin 32) (b : Bool) : Data :=
  ⟨Function.update d.regs 0 b, Function.update d.stacks port (b::d.stacks port)⟩

private theorem writeBit_eval (d : Data) (port : Fin 32) (b : Bool) :
    Eval (sequence [atom (.set 0 b), atom (.push port 0)]) 2 d (pushed d port b) := by
  let a : Data := ⟨Function.update d.regs 0 b,d.stacks⟩
  have hs : Eval (atom (.set 0 b)) 1 d a :=
    .base (.atom _ _)
  have hp : Eval (atom (.push port 0)) 1 a (pushed d port b) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push port (0 : Fin 12)) a
    have he : (StructuredProgram.Atom.push port (0 : Fin 12)).eval a =
        pushed d port b := by
      simp [a,pushed,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,StructuredProgram.State.withPC]
    rw [← he]
    exact h
  exact hs.seq (hp.seq (.base (.skip _)))

private def copied (d : Data) (src dst : Fin 32) : Data :=
  ⟨readRegs d.regs 0 1 none,copyStacks src dst d.stacks⟩

private theorem copy_eval (d : Data) (src dst tmp : Fin 32)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst)
    (htmp : d.stacks tmp = []) :
    Eval (copy src dst tmp) (7*(d.stacks src).length+5) d (copied d src dst) :=
  .call _ (ListRegisterProgram.copy_run src dst tmp 0 1
    hsd hst htd (by decide) d.regs d.stacks htmp)

private theorem port_ne {ports : Fin 4 ↪ Fin 32} {a b : Fin 4} (h : a ≠ b) :
    ports a ≠ ports b := fun he => h (ports.injective he)

/-- The compiled existing record emitter consumes exactly its source
word, prepends its frame to the actual output accumulator, and does not
change any other stack. Its scratch port must be empty on entry. -/
set_option maxHeartbeats 2000000 in
private theorem emitAt_eval (ports : Fin 4 ↪ Fin 32) (d : Data)
    (hs : d.stacks (ports 3) = []) :
    ∃ e : Data, Eval (emitAt ports) (8*(d.stacks (ports 0)).length+11) d e ∧
      e.stacks = Function.update
        (Function.update d.stacks (ports 0) [])
        (ports 2) (true::(Encoding.frame (d.stacks (ports 0))++d.stacks (ports 2))) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 3 (by decide)
  let word := d.stacks (ports 0)
  let work := d.stacks (ports 1)
  let acc := d.stacks (ports 2)
  let a := filterState (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    word work acc []
  let b := filterState true false (d.regs (reg 2)) [] work
    (true::(Encoding.frame word++acc)) []
  have ha : projectState reg ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · rfl
      · rfl
      · rfl
      · exact hs
  have h := compiled_halt_trace
    (OccurrenceProducer.emitWord_eval word work acc (d.regs (reg 0))
      (d.regs (reg 1)) (d.regs (reg 2))) 0 2
  change Trace (compiled OccurrenceProducer.emitWord 0 2) _
    (a.withPC (some (compiled OccurrenceProducer.emitWord 0 2).entry)) (b.withPC none) at h
  rw [← ha] at h
  let e := embedState reg ports d b
  have he := eval_call_from_state (compiled OccurrenceProducer.emitWord 0 2)
    reg ports d reg.injective ports.injective h
  have ht : 3*word.length+3+(5*word.length+7)+1 = 8*word.length+11 := by omega
  rw [ht] at he
  refine ⟨e,he,?_,?_⟩
  · funext j
    by_cases h0 : j = ports 0
    · subst j
      rw [Function.update_of_ne (port_ne (by decide : (0 : Fin 4) ≠ 2)),
        Function.update_self]
      exact embedState_stack reg ports d b ports.injective 0
    by_cases h2 : j = ports 2
    · subst j
      rw [Function.update_self]
      exact embedState_stack reg ports d b ports.injective 2
    rw [Function.update_of_ne h2,Function.update_of_ne h0]
    by_cases h1 : j = ports 1
    · subst j
      exact embedState_stack reg ports d b ports.injective 1
    by_cases h3 : j = ports 3
    · subst j
      exact (embedState_stack reg ports d b ports.injective 3).trans hs.symm
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    fin_cases k
    · exact h0 hk.symm
    · exact h1 hk.symm
    · exact h2 hk.symm
    · exact h3 hk.symm
  · intro j hj
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hk' := congrArg Fin.val hk
    have hlt := k.isLt
    change k.val = j.val at hk'
    omega

/-- One physical cycle edge is exactly one nested encoded clause, with
the negative predecessor followed by the positive successor. -/
def edgeWord (left right : List Bool) : List Bool :=
  Encoding.encodeList id [left,true::right]

/-- Both edge call sites use port 25 for the predecessor and either
port 24 (closing edge) or 26 (path edge) for the successor. All caller
stacks except the formula accumulator are unchanged on return. -/
set_option maxHeartbeats 3000000 in
theorem emitEdge_eval (d : Data) (right : Fin 32)
    (hright : right = 24 ∨ right = 26)
    (h27 : d.stacks 27 = []) (h28 : d.stacks 28 = []) (h29 : d.stacks 29 = []) :
    ∃ t e, t ≤ 40*((d.stacks 25).length+(d.stacks right).length+4) ∧
      Eval (emitEdge 25 right) t d e ∧
      e.stacks = Function.update d.stacks 9
        (true::(Encoding.frame (edgeWord (d.stacks 25) (d.stacks right))++d.stacks 9)) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  have hr27 : right ≠ 27 := by rcases hright with h|h <;> rw [h] <;> decide
  have hr28 : right ≠ 28 := by rcases hright with h|h <;> rw [h] <;> decide
  have hr29 : right ≠ 29 := by rcases hright with h|h <;> rw [h] <;> decide
  have hr9 : right ≠ 9 := by rcases hright with h|h <;> rw [h] <;> decide
  let L := d.stacks 25
  let R := d.stacks right
  let a := pushed d 28 false
  let b := copied a right 27
  let c := pushed b 27 true
  have ha : Eval (seed 28) 2 d a := writeBit_eval d 28 false
  have hb := copy_eval a right 27 29 hr27 hr29 (by decide)
    (by simp [a,pushed,h29])
  have hc : Eval (mark 27) 2 b c := writeBit_eval b 27 true
  have haR : a.stacks right = R := by simp [a,pushed,R,hr28]
  have hc27 : c.stacks 27 = true::R := by
    simp [c,b,a,pushed,copied,copyStacks,R,hr28,h27]
  have hc28 : c.stacks 28 = [false] := by simp [c,b,a,pushed,copied,copyStacks,h28]
  have hc29 : c.stacks 29 = [] := by simp [c,b,a,pushed,copied,copyStacks,h29]
  obtain ⟨u,hu,hus,hur⟩ := emitAt_eval literalRowPorts c hc29
  change u.stacks = Function.update (Function.update c.stacks 27 []) 28
    (true::(Encoding.frame (c.stacks 27)++c.stacks 28)) at hus
  rw [hc27,hc28] at hus
  have hu25 : u.stacks 25 = L := by simp [hus,c,b,a,pushed,copied,copyStacks,L]
  have hu27 : u.stacks 27 = [] := by simp [hus]
  have hu29 : u.stacks 29 = [] := by simp [hus,c,b,a,pushed,copied,copyStacks,h29]
  let v := copied u 25 27
  have hv := copy_eval u 25 27 29 (by decide) (by decide) (by decide) hu29
  have hv27 : v.stacks 27 = L := by simp [v,copied,copyStacks,hu25,hu27]
  have hv28 : v.stacks 28 = Encoding.encodeList id [true::R] := by
    simp [v,copied,copyStacks,hus,Encoding.encodeList]
  have hv29 : v.stacks 29 = [] := by simp [v,copied,copyStacks,hu29]
  obtain ⟨w,hw,hws,hwr⟩ := emitAt_eval literalRowPorts v hv29
  change w.stacks = Function.update (Function.update v.stacks 27 []) 28
    (true::(Encoding.frame (v.stacks 27)++v.stacks 28)) at hws
  rw [hv27,hv28] at hws
  have hw28 : w.stacks 28 = edgeWord L R := by simp [hws,edgeWord,Encoding.encodeList]
  have hw29 : w.stacks 29 = [] := by simp [hws,v,copied,copyStacks,hu29]
  obtain ⟨e,he,hes,her⟩ := emitAt_eval rowRecordPorts w hw29
  change e.stacks = Function.update (Function.update w.stacks 28 []) 9
    (true::(Encoding.frame (w.stacks 28)++w.stacks 9)) at hes
  have hw9 : w.stacks 9 = d.stacks 9 := by
    simp [hws,v,copied,copyStacks,hus,c,b,a,pushed]
  rw [hw28,hw9] at hes
  have hstack : e.stacks = Function.update d.stacks 9
      (true::(Encoding.frame (edgeWord L R)++d.stacks 9)) := by
    funext j
    rw [hes]
    by_cases hj : j = 9
    · subst j; simp
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
    by_cases h : j = 28
    · subst j; simp [h28]
    rw [Function.update_of_ne h,hws,Function.update_of_ne h]
    by_cases h' : j = 27
    · subst j; simp [h27]
    rw [Function.update_of_ne h']
    simp [v,copied,copyStacks,h',hus,h,c,b,a,pushed]
  have hregs (j : Fin 12) (hj : 3 ≤ j.val) : e.regs j = d.regs j := by
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    have hj1 : j ≠ 1 := by intro h; subst j; omega
    rw [her j hj,hwr j hj]
    change readRegs u.regs 0 1 none j = d.regs j
    rw [readRegs_frame _ _ _ _ _ hj0 hj1,hur j hj]
    simp [c,b,a,pushed,copied,readRegs,hj0,hj1]
  have hlen : (edgeWord L R).length = 2*L.length+2*R.length+7 := by
    unfold edgeWord
    rw [Encoding.length_encodeList_cons, Encoding.length_encodeList_cons]
    simp only [id_eq,List.length_cons,Encoding.encodeList,List.length_singleton]
    omega
  have hall := ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hw.seq (he.seq (.base (.skip _))))))))
  refine ⟨2+(7*(a.stacks right).length+5)+(2+(8*(c.stacks (literalRowPorts 0)).length+11)+
      (7*(u.stacks 25).length+5)+(8*(v.stacks (literalRowPorts 0)).length+11)+
      (8*(w.stacks (rowRecordPorts 0)).length+11)),e,?_,?_,hstack,hregs⟩
  · change 2+(7*(a.stacks right).length+5)+(2+(8*(c.stacks 27).length+11)+
      (7*(u.stacks 25).length+5)+(8*(v.stacks 27).length+11)+
      (8*(w.stacks 28).length+11)) ≤ _
    rw [haR,hc27,hu25,hv27,hw28,hlen]
    simp only [List.length_cons]
    change _ ≤ 40*(L.length+R.length+4)
    omega
  · simpa only [emitEdge,sequence,Nat.add_assoc,Nat.add_zero] using hall

#print axioms emitEdge_eval

end GIR.Complexity.OccurrenceReductionMachine
