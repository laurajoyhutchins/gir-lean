import GIR.Complexity.Composition.UnusedHeaderBoundary
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace
import GIR.Complexity.Machine.OccurrenceProducer
import GIR.Complexity.Machine.OccurrenceGroupProducer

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

set_option maxHeartbeats 2000000 in
/-- The compiled existing record emitter consumes exactly its source
word, prepends its frame to the actual output accumulator, and does not
change any other stack. Its scratch port must be empty on entry. -/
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

set_option maxHeartbeats 3000000 in
/-- Both edge call sites use port 25 for the predecessor and either
port 24 (closing edge) or 26 (path edge) for the successor. All caller
stacks except the formula accumulator are unchanged on return. -/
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


private def cleared (d : Data) (port : Fin 32) : Data :=
  ⟨readRegs d.regs 0 1 none, clearStacks port d.stacks⟩

private theorem clear_eval (d : Data) (port : Fin 32) :
    Eval (clear port) (2*(d.stacks port).length+3) d (cleared d port) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

set_option maxHeartbeats 2000000 in
/-- Read a group member in physical source order, without changing the
retained first/previous member or the accumulated rows. -/
private theorem readGroupField_eval (d : Data) (dst : Fin 32)
    (hdst : dst = 24 ∨ dst = 26)
    (word tail : List Bool) (hsource : d.stacks 21 = Encoding.frame word++tail)
    (hscratch : d.stacks 23 = []) (hempty : d.stacks dst = []) :
    ∃ e : Data, Eval (readGroupField dst) (9*word.length+7) d e ∧
      e.stacks = Function.update (Function.update d.stacks 21 tail) dst word ∧
      (∀ j : Fin 12, 2 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 2 (by decide)
  let ports := groupFieldPorts
  have hd21 : dst ≠ 21 := by rcases hdst with h|h <;> rw [h] <;> decide
  have hd23 : dst ≠ 23 := by rcases hdst with h|h <;> rw [h] <;> decide
  let a : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair (d.regs 0) (d.regs 1),
      ParserProgram.pair (Encoding.frame word++tail) []⟩
  let b : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true, ParserProgram.pair tail word.reverse⟩
  have ha : projectState reg ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact hsource
      · exact hscratch
  have ht : Trace ParserProgram.frameProgram (6*word.length+4)
      ((projectState reg ports d).withPC (some ParserProgram.frameProgram.entry))
      (b.withPC none) := by
    rw [ha]
    have h := ParserProgram.frame_trace word tail [] (d.regs 0) (d.regs 1)
    rw [List.append_nil] at h
    exact h
  let c := embedState reg ports d b
  have hc := eval_call_from_state ParserProgram.frameProgram reg ports d
    reg.injective ports.injective ht
  have hcs : c.stacks = Function.update (Function.update d.stacks 21 tail) 23 word.reverse := by
    funext j
    by_cases h21 : j = 21
    · subst j
      simp only [Function.update_of_ne (by decide : (21 : Fin 32) ≠ 23), Function.update_self]
      exact embedState_stack reg ports d b ports.injective 0
    by_cases h23 : j = 23
    · subst j
      rw [Function.update_self]
      exact embedState_stack reg ports d b ports.injective 1
    rw [Function.update_of_ne h23,Function.update_of_ne h21]
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    fin_cases k
    · exact h21 hk.symm
    · exact h23 hk.symm
  let e : Data := ⟨readRegs c.regs 0 1 none, transferStacks 23 dst c.stacks⟩
  have hmove : Eval (move 23 dst) (3*(c.stacks 23).length+3) c e :=
    .call _ (ListRegisterProgram.transfer_run 23 dst 0 1 hd23.symm (by decide) c.regs c.stacks)
  have hlen : (c.stacks 23).length = word.length := by rw [hcs,Function.update_self,List.length_reverse]
  rw [hlen] at hmove
  have he := hc.seq (hmove.seq (.base (.skip _)))
  have htime : (6*word.length+4)+(3*word.length+3+0) = 9*word.length+7 := by omega
  rw [htime] at he
  refine ⟨e,he,?_,?_⟩
  · funext j
    change transferStacks 23 dst c.stacks j = _
    by_cases hd : j = dst
    · subst j
      rw [transferStacks_dst,hcs,Function.update_self,List.reverse_reverse,
        Function.update_self,Function.update_of_ne hd23,Function.update_of_ne hd21,hempty,List.append_nil]
    by_cases h23 : j = 23
    · subst j
      rw [transferStacks_src _ _ _ hd23.symm,Function.update_of_ne hd,
        Function.update_of_ne (by decide : (23 : Fin 32) ≠ 21),hscratch]
    rw [transferStacks_frame _ _ _ _ h23 hd,hcs,Function.update_of_ne h23,
      Function.update_of_ne hd]
  · intro j hj
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    have hj1 : j ≠ 1 := by intro h; subst j; omega
    change readRegs c.regs 0 1 none j = d.regs j
    rw [readRegs_frame _ _ _ _ _ hj0 hj1]
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

private def setReg (d : Data) (j : Fin 12) (b : Bool) : Data :=
  ⟨Function.update d.regs j b,d.stacks⟩

private theorem setReg_eval (d : Data) (j : Fin 12) (b : Bool) :
    Eval (atom (.set j b)) 1 d (setReg d j b) :=
  .base (.atom _ _)

private def poppedGroupTag (d : Data) (tag : Bool) (tail : List Bool) : Data :=
  ⟨readRegs d.regs 10 1 (some tag),Function.update d.stacks 21 tail⟩

private theorem nextGroupTag_eval (d : Data) (tag : Bool) (tail : List Bool)
    (h : d.stacks 21 = tag::tail) :
    Eval nextGroupTag 1 d (poppedGroupTag d tag tail) := by
  apply Eval.base
  have he := StructuredProgram.Eval.atom (.pop (21 : Fin 32) (10 : Fin 12) 1) d
  have hd : (StructuredProgram.Atom.pop (21 : Fin 32) (10 : Fin 12) 1).eval d =
      poppedGroupTag d tag tail := by
    simp [poppedGroupTag,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,StructuredProgram.State.withPC,execInstr,h]
  rw [← hd]
  exact he

set_option maxHeartbeats 3000000 in
/-- One actual path iteration consumes a group record and the next list
tag, emits one exact implication, and advances the retained predecessor.
The marker and first occurrence are preserved. The loop flag records
whether a further member is present; the closing-edge flag is set. -/
theorem cycleBody_eval (d : Data) (word tail : List Bool) (tag : Bool)
    (hsource : d.stacks 21 = Encoding.frame word++tag::tail)
    (h23 : d.stacks 23 = []) (h26 : d.stacks 26 = [])
    (h27 : d.stacks 27 = []) (h28 : d.stacks 28 = []) (h29 : d.stacks 29 = []) :
    ∃ t e, t ≤ 60*((d.stacks 25).length+word.length+4) ∧
      Eval cycleBody t d e ∧
      e.stacks = Function.update
        (Function.update
          (Function.update d.stacks 9
            (true::(Encoding.frame (edgeWord (d.stacks 25) word)++d.stacks 9)))
          25 word) 21 tail ∧
      e.regs 10 = tag ∧ e.regs 11 = true ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  obtain ⟨a,ha,has,har⟩ := readGroupField_eval d 26 (Or.inr rfl) word (tag::tail)
    hsource h23 h26
  have ha25 : a.stacks 25 = d.stacks 25 := by simp [has]
  have ha26 : a.stacks 26 = word := by simp [has]
  obtain ⟨t,b,ht,hb,hbs,hbr⟩ := emitEdge_eval a 26 (Or.inr rfl)
    (by simp [has,h27]) (by simp [has,h28]) (by simp [has,h29])
  let c := cleared b 25
  have hc := clear_eval b 25
  let u := copied c 26 25
  have hu := copy_eval c 26 25 29 (by decide) (by decide) (by decide)
    (by simp [c,cleared,clearStacks,hbs,has,h29])
  let v := cleared u 26
  have hv := clear_eval u 26
  let w := setReg v 11 true
  have hw := setReg_eval v 11 true
  have hnext : w.stacks 21 = tag::tail := by
    simp [w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has]
  let e := poppedGroupTag w tag tail
  have he := nextGroupTag_eval w tag tail hnext
  have h25 : b.stacks 25 = d.stacks 25 := by simp [hbs,ha25]
  have h26c : c.stacks 26 = word := by simp [c,cleared,clearStacks,hbs,ha26]
  have h26u : u.stacks 26 = word := by simp [u,copied,copyStacks,h26c]
  have hall := ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hw.seq (he.seq (.base (.skip _))))))))
  refine ⟨9*word.length+7+(t+(2*(b.stacks 25).length+3+
    (7*(c.stacks 26).length+5+(2*(u.stacks 26).length+3+(1+(1+0)))))),
    e,?_,?_,?_,?_,?_,?_⟩
  · rw [h25,h26c,h26u] 
    rw [ha25,ha26] at ht
    omega
  · exact hall
  · funext j
    by_cases h9 : j = 9
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has,ha25,ha26]
    by_cases h25j : j = 25
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has]
    by_cases h21 : j = 21
    · subst j
      simp [e,poppedGroupTag]
    by_cases h26j : j = 26
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,h26]
    simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has,
      h9,h25j,h21,h26j]
  · simp [e,poppedGroupTag,readRegs]
  · simp [e,poppedGroupTag,w,setReg,readRegs]
  · intro j hj hj10 hj11
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    have hj1 : j ≠ 1 := by intro h; subst j; omega
    simp only [e,poppedGroupTag,w,setReg,v,cleared,u,copied,c]
    rw [readRegs_frame _ _ _ _ _ hj10 hj1,Function.update_of_ne hj11,
      readRegs_frame _ _ _ _ _ hj0 hj1,readRegs_frame _ _ _ _ _ hj0 hj1,
      readRegs_frame _ _ _ _ _ hj0 hj1,hbr j hj,har j (by omega)]

#print axioms cycleBody_eval


/-- Path edges in their actual visitation order, excluding the closing
edge. The last retained word is defined by the same successive path. -/
def pathEdges (first : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | w::ws => edgeWord first w :: pathEdges w ws

def pathEnd (first : List Bool) : List (List Bool) → List Bool
  | [] => first
  | w::ws => pathEnd w ws

private def pathCursor (words : List (List Bool)) (suffix : List Bool) : List Bool :=
  match words with
  | [] => suffix
  | w::ws => Encoding.frame w++Encoding.encodeList id ws++suffix

set_option maxHeartbeats 3000000 in
/-- The actual group path loop produces every consecutive edge, in
reverse accumulator order. It preserves the retained first member
and marker stack. The bound is linear in the number of edges and
the maximum encoded member width. -/
theorem cycleLoop_eval (d : Data) (words acc : List (List Bool))
    (suffix : List Bool) (B : Nat)
    (hprev : (d.stacks 25).length ≤ B)
    (hwords : ∀ w ∈ words, w.length ≤ B)
    (hsource : d.stacks 21 = pathCursor words suffix)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (htag : d.regs 10 = !words.isEmpty)
    (hscratch : ∀ j : Fin 32, j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 →
      d.stacks j = []) :
    ∃ t e, t ≤ (60*(2*B+4)+1)*words.length+1 ∧
      Eval (.while 10 cycleBody) t d e ∧
      e.stacks 9 = Encoding.encodeList id ((pathEdges (d.stacks 25) words).reverse++acc) ∧
      e.stacks 25 = pathEnd (d.stacks 25) words ∧ e.stacks 21 = suffix ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 25 → j ≠ 21 → e.stacks j = d.stacks j) ∧
      e.regs 10 = false ∧ e.regs 11 = (d.regs 11 || !words.isEmpty) ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  induction words generalizing d acc with
  | nil =>
    have hf : d.regs 10 = false := htag
    refine ⟨1,d,by simp,Eval.while_false hf,?_,rfl,hsource,?_,hf,?_,?_⟩
    · simpa [pathEdges] using hrows
    · intros; rfl
    · simp
    · intros; rfl
  | cons w ws ih =>
    let tail := pathCursor ws suffix
    let tag := !ws.isEmpty
    have hword := hwords w (by simp)
    have hs : d.stacks 21 = Encoding.frame w++tag::tail := by
      rw [hsource]
      cases ws <;> simp [pathCursor,tail,tag,Encoding.encodeList,List.append_assoc]
    obtain ⟨t,a,ht,he,has,ha10,ha11,har⟩ :=
      cycleBody_eval d w tail tag hs
        (hscratch 23 (by simp)) (hscratch 26 (by simp))
        (hscratch 27 (by simp)) (hscratch 28 (by simp)) (hscratch 29 (by simp))
    have ha25 : a.stacks 25 = w := by simp [has]
    have ha21 : a.stacks 21 = tail := by simp [has]
    have ha9 : a.stacks 9 = Encoding.encodeList id (edgeWord (d.stacks 25) w::acc) := by
      simp [has,hrows,Encoding.encodeList]
    have haf (j : Fin 32) (h9 : j ≠ 9) (h25 : j ≠ 25) (h21 : j ≠ 21) :
        a.stacks j = d.stacks j := by simp [has,h9,h25,h21]
    have hascratch (j : Fin 32)
        (hj : j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29) : a.stacks j = [] := by
      rcases hj with h|h|h|h|h <;> subst j <;> simp [has] <;> apply hscratch <;> simp
    obtain ⟨u,e,hu,hl,he9,he25,he21,hef,he10,he11,her⟩ :=
      ih a (edgeWord (d.stacks 25) w::acc) (by rw [ha25]; exact hword)
        (fun x hx => hwords x (by simp [hx])) ha21 ha9 ha10 hascratch
    have htrue : d.regs 10 = true := htag
    refine ⟨t+u+1,e,?_,Eval.while_true htrue he hl,?_,?_,he21,?_,he10,?_,?_⟩
    · have hstep : t ≤ 60*(2*B+4) := by omega
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · rw [ha25] at he9
      simpa only [pathEdges,List.reverse_cons,List.append_assoc,List.singleton_append] using he9
    · simpa only [pathEnd,ha25] using he25
    · intro j h9 h25 h21
      exact (hef j h9 h25 h21).trans (haf j h9 h25 h21)
    · simp [he11,ha11]
    · intro j hj h10 h11
      exact (her j hj h10 h11).trans (har j hj h10 h11)

#print axioms cycleLoop_eval


/-- Cycle records in forward emission order; empty and singleton groups
have no edges. -/
def cycleWords : List (List Bool) → List (List Bool)
  | [] | [_] => []
  | a::b::ws => pathEdges a (b::ws) ++ [edgeWord (pathEnd a (b::ws)) a]

private theorem pathEnd_mem (a : List Bool) (ws : List (List Bool)) :
    pathEnd a ws ∈ a::ws := by
  induction ws generalizing a with
  | nil => simp [pathEnd]
  | cons w ws ih =>
    exact List.mem_cons_of_mem _ (ih w)

private def groupScratch (d : Data) : Prop :=
  ∀ j : Fin 32, j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
    j = 27 ∨ j = 28 ∨ j = 29 → d.stacks j = []

private theorem groupScratch_get (d : Data) (h : groupScratch d)
    (j : Fin 32) (hj : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
      j = 27 ∨ j = 28 ∨ j = 29) : d.stacks j = [] := h j hj

private theorem clearPair_eval (d : Data) :
    Eval (sequence [clear 24,clear 25])
      (2*(d.stacks 24).length+3+(2*(d.stacks 25).length+3))
      d (cleared (cleared d 24) 25) := by
  have h := clear_eval (cleared d 24) 25
  have hlen : ((cleared d 24).stacks 25).length = (d.stacks 25).length := by
    simp [cleared,clearStacks]
  rw [hlen] at h
  simpa only [sequence,Nat.add_zero] using
    (clear_eval d 24).seq (h.seq (.base (.skip _)))

private theorem popGroupList_eval (d : Data) (words : List (List Bool)) (suffix : List Bool)
    (h : d.stacks 21 = Encoding.encodeList id words++suffix) :
    Eval nextGroupTag 1 d (poppedGroupTag d (!words.isEmpty) (pathCursor words suffix)) := by
  apply nextGroupTag_eval
  rw [h]
  cases words <;> rfl

private theorem closeGroup_eval (d : Data) (first prev : List Bool)
    (ws : List (List Bool)) (acc : List (List Bool)) (B : Nat)
    (hf : d.stacks 24 = first) (hp : d.stacks 25 = prev)
    (hfirst : first.length ≤ B) (hprev : prev.length ≤ B)
    (hr : d.stacks 9 = Encoding.encodeList id acc)
    (hflag : d.regs 11 = !ws.isEmpty)
    (h27 : d.stacks 27 = []) (h28 : d.stacks 28 = []) (h29 : d.stacks 29 = []) :
    ∃ t e, t ≤ 80*B+161 ∧
      Eval (.ite 11 (emitEdge 25 24) (.base .skip)) t d e ∧
      e.stacks 9 = Encoding.encodeList id
        ((if ws.isEmpty then [] else [edgeWord prev first])++acc) ∧
      (∀ j : Fin 32, j ≠ 9 → e.stacks j = d.stacks j) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  cases ws with
  | nil =>
    have hz : d.regs 11 = false := hflag
    refine ⟨1,d,by omega,Eval.ite_false hz (.base (.skip _)),?_,?_,?_⟩
    · simpa using hr
    · intros; rfl
    · intros; rfl
  | cons w ws =>
    have ht : d.regs 11 = true := hflag
    obtain ⟨t,e,htime,he,hes,her⟩ := emitEdge_eval d 24 (Or.inl rfl) h27 h28 h29
    refine ⟨t+1,e,?_,Eval.ite_true ht he,?_,?_,her⟩
    · rw [hf,hp] at htime; omega
    · simp [hes,hf,hp,hr,Encoding.encodeList]
    · intro j hj
      simp [hes,hj]

set_option maxHeartbeats 5000000 in
/-- Complete measured group service: zero edges for zero or one copy,
the exact directed cycle otherwise, and one used-variable marker iff
nonempty. Every scratch port is returned to its original empty state.
The ambient-loop registers (8 and 9) are preserved. -/
theorem emitGroup_eval (d : Data) (words acc : List (List Bool))
    (suffix : List Bool) (B : Nat)
    (hwords : ∀ w ∈ words, w.length ≤ B)
    (hsource : d.stacks 21 = Encoding.encodeList id words++suffix)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hscratch : groupScratch d) :
    ∃ t e, t ≤ (60*(2*B+4)+1)*words.length+200*(B+1) ∧
      Eval emitGroup t d e ∧
      e.stacks 9 = Encoding.encodeList id ((cycleWords words).reverse++acc) ∧
      e.stacks 21 = suffix ∧
      e.stacks 22 = (if words.isEmpty then d.stacks 22 else true::d.stacks 22) ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 21 → j ≠ 22 → e.stacks j = d.stacks j) ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  let a := setReg d 11 false
  have ha := setReg_eval d 11 false
  have ha21 : a.stacks 21 = Encoding.encodeList id words++suffix := hsource
  let b := poppedGroupTag a (!words.isEmpty) (pathCursor words suffix)
  have hb := popGroupList_eval a words suffix ha21
  have hb10 : b.regs 10 = !words.isEmpty := by simp [b,poppedGroupTag,readRegs]
  have hb11 : b.regs 11 = false := by simp [b,poppedGroupTag,a,setReg,readRegs]
  have hbf (j : Fin 32) (hj : j ≠ 21) : b.stacks j = d.stacks j := by
    simp [b,poppedGroupTag,a,setReg,hj]
  have hbr (j : Fin 12) (hj : 3 ≤ j.val) (h10 : j ≠ 10) (h11 : j ≠ 11) :
      b.regs j = d.regs j := by
    have h1 : j ≠ 1 := by intro h; subst j; omega
    simp [b,poppedGroupTag,a,setReg,readRegs,h10,h11,h1]
  cases words with
  | nil =>
    have hz : b.regs 10 = false := hb10
    have hc := Eval.ite_false (test := (10 : Fin 12)) hz
      (Eval.base (StructuredProgram.Eval.skip b))
    refine ⟨3,b,by simp; omega,?_,?_,?_,?_,?_,hbr⟩
    · exact ha.seq (hb.seq (hc.seq (.base (.skip _))))
    · simpa [cycleWords] using (hbf 9 (by decide)).trans hrows
    · simp [b,poppedGroupTag,pathCursor]
    · simpa using hbf 22 (by decide)
    · intro j _ h21 _
      exact hbf j h21
  | cons first ws =>
    have hf := hwords first (by simp)
    have ht : b.regs 10 = true := hb10
    let c := pushed b 22 true
    have hc : Eval (mark 22) 2 b c := writeBit_eval b 22 true
    have hc21 : c.stacks 21 = Encoding.frame first++(Encoding.encodeList id ws++suffix) := by
      simp [c,pushed,b,poppedGroupTag,pathCursor,List.append_assoc]
    have hcf (j : Fin 32) (h21 : j ≠ 21) (h22 : j ≠ 22) :
        c.stacks j = d.stacks j := by simp [c,pushed,h22,hbf j h21]
    obtain ⟨u,hu,hus,hur⟩ := readGroupField_eval c 24 (Or.inl rfl) first
      (Encoding.encodeList id ws++suffix) hc21
      (by rw [hcf 23 (by decide) (by decide)]; exact hscratch 23 (by simp))
      (by rw [hcf 24 (by decide) (by decide)]; exact hscratch 24 (by simp))
    let v := copied u 24 25
    have hv := copy_eval u 24 25 29 (by decide) (by decide) (by decide)
      (by rw [hus]; simp; rw [hcf 29 (by decide) (by decide)]; exact hscratch 29 (by simp))
    have hu24 : u.stacks 24 = first := by simp [hus]
    have hv24 : v.stacks 24 = first := by simp [v,copied,copyStacks,hu24]
    have hv25 : v.stacks 25 = first := by
      simp [v,copied,copyStacks,hu24,hus,hcf 25 (by decide) (by decide),hscratch 25 (by simp)]
    have hv21 : v.stacks 21 = Encoding.encodeList id ws++suffix := by
      simp [v,copied,copyStacks,hus]
    let w := poppedGroupTag v (!ws.isEmpty) (pathCursor ws suffix)
    have hw := popGroupList_eval v ws suffix hv21
    have hwf (j : Fin 32) (h21 : j ≠ 21) (h22 : j ≠ 22)
        (h24 : j ≠ 24) (h25 : j ≠ 25) : w.stacks j = d.stacks j := by
      simp [w,poppedGroupTag,v,copied,copyStacks,hus,h21,h24,h25,hcf j h21 h22]
    have hw25 : w.stacks 25 = first := by simp [w,poppedGroupTag,hv25]
    have hw24 : w.stacks 24 = first := by simp [w,poppedGroupTag,hv24]
    have hw22 : w.stacks 22 = true::d.stacks 22 := by
      simp [w,poppedGroupTag,v,copied,copyStacks,hus,c,pushed,hbf 22 (by decide)]
    have hw11 : w.regs 11 = false := by
      simp [w,poppedGroupTag,v,copied,readRegs,hur 11 (by decide),c,pushed,hb11]
    have hw10 : w.regs 10 = !ws.isEmpty := by simp [w,poppedGroupTag,readRegs]
    have hwr (j : Fin 12) (hj : 3 ≤ j.val) (h10 : j ≠ 10) (h11 : j ≠ 11) :
        w.regs j = d.regs j := by
      have h0 : j ≠ 0 := by intro h; subst j; omega
      have h1 : j ≠ 1 := by intro h; subst j; omega
      simp [w,poppedGroupTag,v,copied,readRegs,h10,h1,h0,hur j (by omega),c,pushed,
        hbr j hj h10 h11]
    have hwscratch : ∀ j : Fin 32, j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 →
        w.stacks j = [] := by
      intro j hj
      rcases hj with h|h|h|h|h <;> subst j <;>
        rw [hwf _ (by decide) (by decide) (by decide) (by decide)] <;>
        apply hscratch <;> simp
    obtain ⟨t,x,htime,hloop,hx9,hx25,hx21,hxf,hx10,hx11,hxr⟩ :=
      cycleLoop_eval w ws acc suffix B (by rw [hw25]; exact hf)
        (fun l hl => hwords l (by simp [hl])) (by simp [w,poppedGroupTag])
        ((hwf 9 (by decide) (by decide) (by decide) (by decide)).trans hrows)
        hw10 hwscratch
    rw [hw25] at hx9 hx25
    have hx24 : x.stacks 24 = first := (hxf 24 (by decide) (by decide) (by decide)).trans hw24
    have hxprev : (pathEnd first ws).length ≤ B := hwords _ (pathEnd_mem first ws)
    have hxflag : x.regs 11 = !ws.isEmpty := by rw [hx11,hw11]; simp
    obtain ⟨tc,y,htc,hclose,hy9,hyf,hyr⟩ := closeGroup_eval x first (pathEnd first ws) ws
      ((pathEdges first ws).reverse++acc) B hx24 hx25 hf hxprev hx9 hxflag
      ((hxf 27 (by decide) (by decide) (by decide)).trans (hwscratch 27 (by simp)))
      ((hxf 28 (by decide) (by decide) (by decide)).trans (hwscratch 28 (by simp)))
      ((hxf 29 (by decide) (by decide) (by decide)).trans (hwscratch 29 (by simp)))
    have hy24 : y.stacks 24 = first := (hyf 24 (by decide)).trans hx24
    have hy25 : y.stacks 25 = pathEnd first ws := (hyf 25 (by decide)).trans hx25
    let e := cleared (cleared y 24) 25
    have hclear := clearPair_eval y
    have hbranch := hc.seq (hu.seq (hv.seq (hw.seq (hloop.seq
      (hclose.seq ((clear_eval y 24).seq
        ((clear_eval (cleared y 24) 25).seq (.base (.skip _)))))))))
    have hwhole := ha.seq (hb.seq ((Eval.ite_true (test := (10 : Fin 12)) ht hbranch).seq
      (.base (.skip _))))
    refine ⟨_,e,?_,hwhole,?_,?_,?_,?_,?_⟩
    · have hlen : ((cleared y 24).stacks 25).length = (pathEnd first ws).length := by
        simp [cleared,clearStacks,hy25]
      rw [hu24,hy24,hlen]
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · have hcword : (cycleWords (first::ws)).reverse++acc =
          (if ws.isEmpty then [] else [edgeWord (pathEnd first ws) first])++
            ((pathEdges first ws).reverse++acc) := by
        cases ws <;> simp [cycleWords,pathEdges,List.reverse_append,List.append_assoc]
      simpa [e,cleared,clearStacks,hcword] using hy9
    · simpa [e,cleared,clearStacks,hyf 21 (by decide)] using hx21
    · have h := (hyf 22 (by decide)).trans
        ((hxf 22 (by decide) (by decide) (by decide)).trans hw22)
      simpa [e,cleared,clearStacks] using h
    · intro j h9 h21 h22
      by_cases h24 : j = 24
      · subst j; simp [e,cleared,clearStacks,hscratch 24 (by simp)]
      by_cases h25 : j = 25
      · subst j; simp [e,cleared,clearStacks,hscratch 25 (by simp)]
      have h := (hyf j h9).trans ((hxf j h9 h25 h21).trans (hwf j h21 h22 h24 h25))
      simpa [e,cleared,clearStacks,h24,h25] using h
    · intro j hj h10 h11
      have h0 : j ≠ 0 := by intro h; subst j; omega
      have h1 : j ≠ 1 := by intro h; subst j; omega
      simp [e,cleared,readRegs,h0,h1,hyr j hj,hxr j hj h10 h11,hwr j hj h10 h11]

#print axioms emitGroup_eval


/-! Relocate the existing stable reversal and group scan with their
actual trace witnesses. Only the designated source and accumulator
ports change; untouched ports do not acquire implicit input data. -/
private def moved (d : Data) (src dst : Fin 32) : Data :=
  ⟨readRegs d.regs 0 1 none,transferStacks src dst d.stacks⟩

private theorem move_eval (d : Data) (src dst : Fin 32) (h : src ≠ dst) :
    Eval (move src dst) (3*(d.stacks src).length+3) d (moved d src dst) :=
  .call _ (ListRegisterProgram.transfer_run src dst 0 1 h (by decide) d.regs d.stacks)

open SubexpNormalizeProgram (reverseRecords_eval reverseRecords_budget)

set_option maxHeartbeats 3000000 in
private theorem reverseAt_eval (ports : Fin 4 ↪ Fin 32) (d : Data)
    (records acc : List (List Bool)) (suffix : List Bool)
    (hsource : d.stacks (ports 0) = Encoding.encodeList id records++suffix)
    (hacc : d.stacks (ports 2) = Encoding.encodeList id acc)
    (hs : d.stacks (ports 3) = []) :
    ∃ t e, t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records ∧
      Eval (reverseRecordsAt ports) t d e ∧
      e.stacks = Function.update (Function.update d.stacks (ports 0) suffix)
        (ports 2) (Encoding.encodeList id (records.reverse++acc)) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 3 (by decide)
  let work := d.stacks (ports 1)
  let a := filterState (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (Encoding.encodeList id records++suffix) work (Encoding.encodeList id acc) []
  let b := filterState false true false suffix work
    (Encoding.encodeList id (records.reverse++acc)) []
  have ha : projectState reg ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact hsource
      · rfl
      · exact hacc
      · exact hs
  obtain ⟨t,ht,h⟩ := reverseRecords_eval records acc suffix work
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have tr := compiled_halt_trace h 0 2
  change Trace SubexpNormalizeProgram.reverseRecordsProgram _
    (a.withPC (some SubexpNormalizeProgram.reverseRecordsProgram.entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg ports d b
  have he := eval_call_from_state SubexpNormalizeProgram.reverseRecordsProgram
    reg ports d reg.injective ports.injective tr
  refine ⟨t+1,e,by omega,he,?_,?_⟩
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
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

open OccurrenceGroupProducer (groupWords scanCost)

set_option maxHeartbeats 3000000 in
private theorem groupProducer_eval (d : Data) (words : List (List Bool))
    (query : List Bool) (B : Nat)
    (hq : query.length ≤ B+1)
    (hw : ∀ w ∈ words, w.length ≤ B+1) (hl : words.length ≤ B)
    (hs : d.stacks 13 = Encoding.encodeList id words)
    (hquery : d.stacks 15 = query.reverse)
    (hindex : d.stacks 18 = Encoding.encodeNat 0)
    (hacc : d.stacks 19 = [false])
    (h14 : d.stacks 14 = []) (h16 : d.stacks 16 = [])
    (h17 : d.stacks 17 = []) (h20 : d.stacks 20 = []) :
    ∃ t e, t ≤ 150*(B+1)*words.length+3 ∧ Eval groupProducer t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update d.stacks 13 []) 18
          (Encoding.encodeNat (2*words.length))) 19
        (Encoding.encodeList id (groupWords query words 0).reverse) ∧
      (∀ j : Fin 12, 8 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 8 (by decide)
  let rs := d.regs ∘ reg
  let a := OccurrenceGroupProducer.state rs (Encoding.encodeList id words)
    [] query.reverse [] [] (Encoding.encodeNat 0) [false] []
  have ha : projectState reg groupPorts d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact hs
      · exact h14
      · exact hquery
      · exact h16
      · exact h17
      · exact hindex
      · exact hacc
      · exact h20
  obtain ⟨t,rf,ht,h⟩ := OccurrenceGroupProducer.scan_polynomial words query [] 0 rs []
    B hq hw (by omega)
  simp only [List.append_nil,Nat.zero_add] at h
  let b := OccurrenceGroupProducer.state rf [] [] query.reverse [] []
    (Encoding.encodeNat (2*words.length))
    (Encoding.encodeList id (groupWords query words 0).reverse) []
  have tr := compiled_halt_trace h 0 6
  change Trace (compiled OccurrenceGroupProducer.scan 0 6) _
    (a.withPC (some (compiled OccurrenceGroupProducer.scan 0 6).entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg groupPorts d b
  have he := eval_call_from_state (compiled OccurrenceGroupProducer.scan 0 6)
    reg groupPorts d reg.injective groupPorts.injective tr
  refine ⟨t+1,e,by omega,he,?_,?_⟩
  · funext j
    by_cases h13 : j = 13
    · subst j; simp only [Function.update_of_ne (by decide : (13 : Fin 32) ≠ 19),
        Function.update_of_ne (by decide : (13 : Fin 32) ≠ 18),Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 0
    by_cases h18 : j = 18
    · subst j; simp only [Function.update_of_ne (by decide : (18 : Fin 32) ≠ 19),Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 5
    by_cases h19 : j = 19
    · subst j; rw [Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 6
    rw [Function.update_of_ne h19,Function.update_of_ne h18,Function.update_of_ne h13]
    by_cases hin : ∃ k, groupPorts k = j
    · obtain ⟨k,rfl⟩ := hin
      rw [embedState_stack reg groupPorts d b groupPorts.injective]
      fin_cases k
      · exact False.elim (h13 rfl)
      · exact h14.symm
      · exact hquery.symm
      · exact h16.symm
      · exact h17.symm
      · exact False.elim (h18 rfl)
      · exact False.elim (h19 rfl)
      · exact h20.symm
    · exact embedState_stack_frame reg groupPorts d b j hin
  · intro j hj
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

/-- No selection can create extra occurrence records or words beyond
the width of the final visited index. -/
theorem groupWords_sizes (query : List Bool) (words : List (List Bool))
    (i B : Nat) (hi : i+words.length ≤ B) :
    (groupWords query words i).length ≤ words.length ∧
      ∀ w ∈ groupWords query words i, w.length ≤ 2*B+1 := by
  induction words generalizing i with
  | nil => simp [groupWords]
  | cons w ws ih =>
    have h := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    by_cases hm : w = query
    · simp only [groupWords,hm,if_pos,List.length_cons,List.mem_cons]
      refine ⟨by omega,?_⟩
      intro u hu
      rcases hu with rfl | hu
      · rw [Encoding.length_encodeNat]
        simp only [List.length_cons] at hi
        omega
      · exact h.2 u hu
    · simp only [groupWords,hm,if_neg,List.length_cons]
      exact ⟨by omega,h.2⟩

private theorem listLength_sum_le (words : List (List Bool)) (B : Nat)
    (h : ∀ w ∈ words, w.length ≤ B) :
    (words.map List.length).sum ≤ B*words.length := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hh := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem reverseCost_le (words : List (List Bool)) (B : Nat)
    (h : ∀ w ∈ words, w.length ≤ B) :
    4+RecordPrograms.budget (fun bits => 5*bits.length+12) words ≤
      4+(11*B+19)*words.length := by
  rw [reverseRecords_budget]
  have hs := listLength_sum_le words B h
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

/-- All transient variable-scan and cycle ports are empty at the outer
loop boundary. The original list and query live outside this region. -/
def variableScratch (d : Data) : Prop :=
  ∀ j : Fin 32, (13 ≤ j.val ∧ j.val ≤ 21) ∨ (23 ≤ j.val ∧ j.val ≤ 29) →
    d.stacks j = []

private theorem variableScratch_group (d : Data) (h : variableScratch d) :
    groupScratch d := by
  intro j hj
  apply h
  right
  rcases hj with h|h|h|h|h|h|h <;> subst j <;> decide

private def variablePrefix : Code :=
  sequence [copy 10 13 17, copy 12 17 29, move 17 15,
    seed 18, seed 19, groupProducer, clear 15, clear 18,
    seed 21, reverseRecordsAt groupReversePorts]

set_option maxHeartbeats 5000000 in
/-- Produce the actual selected group for the current runtime query.
This is the fixed prefix of visitVariable, not an assumed lookup.
It copies the original IDs, reverses a query copy, scans, clears
the scan ports, and restores selected records to forward order. -/
theorem variablePrefix_eval (d : Data) (words : List (List Bool)) (j B : Nat)
    (hj : j ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hs : variableScratch d) :
    ∃ t e, t ≤ 300*(B+1)*(words.length+1) ∧ Eval variablePrefix t d e ∧
      e.stacks = Function.update d.stacks 21
        (Encoding.encodeList id (groupWords (Encoding.encodeNat j) words 0)) ∧
      (∀ k : Fin 12, 8 ≤ k.val → e.regs k = d.regs k) := by
  let query := Encoding.encodeNat j
  let group := groupWords query words 0
  have hqlen : query.length ≤ B+1 := by simp [query]; omega
  have hsourceLen : (Encoding.encodeList id words).length ≤ 1+(2*(B+1)+2)*words.length :=
    Encoding.length_encodeList_upper id words (B+1) hw
  obtain ⟨hgl,hgw⟩ := groupWords_sizes query words 0 B (by omega)
  let a := copied d 10 13
  have ha := copy_eval d 10 13 17 (by decide) (by decide) (by decide) (hs 17 (by decide))
  let b := copied a 12 17
  have hb := copy_eval a 12 17 29 (by decide) (by decide) (by decide)
    (by simp [a,copied,copyStacks,hs 29 (by decide)])
  let c := moved b 17 15
  have hc := move_eval b 17 15 (by decide)
  let u := pushed c 18 false
  have hu := writeBit_eval c 18 false
  let v := pushed u 19 false
  have hv := writeBit_eval u 19 false
  have hv13 : v.stacks 13 = Encoding.encodeList id words := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,horig,hs 13 (by decide)]
  have hv15 : v.stacks 15 = query.reverse := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hq,query,
      hs 15 (by decide),hs 17 (by decide)]
  have hv18 : v.stacks 18 = Encoding.encodeNat 0 := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hs 18 (by decide),Encoding.encodeNat]
  have hv19 : v.stacks 19 = [false] := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hs 19 (by decide)]
  have hvf (k : Fin 32) (h13 : k ≠ 13) (h17 : k ≠ 17) (h15 : k ≠ 15)
      (h18 : k ≠ 18) (h19 : k ≠ 19) : v.stacks k = d.stacks k := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,h13,h17,h15,h18,h19]
  have hv17 : v.stacks 17 = [] := by simp [v,u,pushed,c,moved,transferStacks]
  obtain ⟨t,w,ht,hwrun,hws,hwr⟩ := groupProducer_eval v words query B hqlen hw hl
    hv13 hv15 hv18 hv19
    (by rw [hvf 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 14 (by decide))
    (by rw [hvf 16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 16 (by decide))
    hv17
    (by rw [hvf 20 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 20 (by decide))
  let x := cleared w 15
  let y := cleared x 18
  let z := pushed y 21 false
  have hx := clear_eval w 15
  have hy := clear_eval x 18
  have hz := writeBit_eval y 21 false
  have hz19 : z.stacks 19 = Encoding.encodeList id group.reverse := by simp [z,y,x,pushed,cleared,clearStacks,hws,group]
  have hz21 : z.stacks 21 = [false] := by
    simp [z,y,x,pushed,cleared,clearStacks,hws,hvf 21 (by decide) (by decide) (by decide) (by decide) (by decide),hs 21 (by decide)]
  have hz17 : z.stacks 17 = [] := by simp [z,y,x,pushed,cleared,clearStacks,hws,hv17]
  obtain ⟨tr,e,htr,he,hes,her⟩ := reverseAt_eval groupReversePorts z group.reverse [] []
    (by simpa only [List.append_nil] using hz19)
    hz21 hz17
  change e.stacks = Function.update (Function.update z.stacks 19 []) 21
    (Encoding.encodeList id (group.reverse.reverse++[])) at hes
  simp only [List.reverse_reverse,List.append_nil] at hes
  have hstack : e.stacks = Function.update d.stacks 21 (Encoding.encodeList id group) := by
    funext k
    by_cases h21 : k = 21
    · subst k; simp [hes]
    rw [Function.update_of_ne h21,hes,Function.update_of_ne h21]
    by_cases h19 : k = 19
    · subst k; simp [hs 19 (by decide)]
    by_cases h18 : k = 18
    · subst k; simp [z,y,pushed,cleared,clearStacks,hs 18 (by decide)]
    by_cases h15 : k = 15
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hs 15 (by decide)]
    by_cases h13 : k = 13
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hws,hs 13 (by decide)]
    by_cases h17 : k = 17
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hws,hv17,hs 17 (by decide)]
    simp [h19,z,y,x,pushed,cleared,clearStacks,hws,h21,h18,h15,h13,h17,
      hvf k h13 h17 h15 h18 h19]
  have hregs (k : Fin 12) (hk : 8 ≤ k.val) : e.regs k = d.regs k := by
    have h0 : k ≠ 0 := by intro h; subst k; omega
    have h1 : k ≠ 1 := by intro h; subst k; omega
    rw [her k (by omega)]
    simp [z,y,x,pushed,cleared,readRegs,h0,h1,hwr k hk,
      v,u,c,moved,b,a,copied]
  have h12 : a.stacks 12 = query := by simp [a,copied,copyStacks,hq,query]
  have hb17 : b.stacks 17 = query := by simp [b,copied,copyStacks,h12,a,hs 17 (by decide)]
  have hw15 : w.stacks 15 = query.reverse := by simp [hws,hv15]
  have hx18 : x.stacks 18 = Encoding.encodeNat (2*words.length) := by
    simp [x,cleared,clearStacks,hws]
  have hrev := reverseCost_le group.reverse (2*B+1)
    (by intro u hu; exact hgw u (by simpa using hu))
  simp only [List.length_reverse] at hrev
  have hall := ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hwrun.seq (hx.seq (hy.seq (hz.seq
    (he.seq (.base (.skip _)))))))))))
  refine ⟨_,e,?_,hall,hstack,hregs⟩
  rw [horig,h12,hb17,hw15,hx18]
  simp only [List.length_reverse,Encoding.length_encodeNat]
  have hgcost : (11*(2*B+1)+19)*group.length ≤ (11*(2*B+1)+19)*words.length :=
    Nat.mul_le_mul_left _ hgl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

#print axioms variablePrefix_eval


/-- Concatenation of fixed command lists preserves the actual execution
and its exact step sum. This avoids recompiling or changing visitVariable
merely to accommodate the proof's grouping. -/
private theorem sequence_append_eval (xs ys : List Code) {t u : Nat} {d e f : Data}
    (h : Eval (sequence xs) t d e) (g : Eval (sequence ys) u e f) :
    Eval (sequence (xs++ys)) (t+u) d f := by
  induction xs generalizing t d e with
  | nil =>
    cases h with
    | base h =>
      cases h
      simpa only [List.nil_append,Nat.zero_add] using g
  | cons x xs ih =>
    cases h with
    | seq hfirst hrest =>
      simpa only [List.cons_append,sequence,Nat.add_assoc] using
        hfirst.seq (ih hrest g)

private def variableCursor : Nat → List Bool
  | 0 => []
  | k+1 => Encoding.encodeNat k

private theorem headerCursor (k : Nat) :
    Encoding.encodeNat k = decide (0 < k)::variableCursor k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Encoding.encodeNat,variableCursor,Nat.zero_lt_succ,decide_true,
      List.replicate_succ,List.cons_append]

private def poppedVariableTag (d : Data) (k : Nat) : Data :=
  ⟨readRegs d.regs 8 9 (some (decide (0 < k))),
    Function.update d.stacks 11 (variableCursor k)⟩

private theorem nextVariableTag_eval (d : Data) (k : Nat)
    (h : d.stacks 11 = Encoding.encodeNat k) :
    Eval nextVariableTag 1 d (poppedVariableTag d k) := by
  apply Eval.base
  have he := StructuredProgram.Eval.atom (.pop (11 : Fin 32) (8 : Fin 12) 9) d
  have hd : (StructuredProgram.Atom.pop (11 : Fin 32) (8 : Fin 12) 9).eval d =
      poppedVariableTag d k := by
    rw [headerCursor] at h
    simp [poppedVariableTag,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,StructuredProgram.State.withPC,execInstr,h]
  rw [← hd]
  exact he

set_option maxHeartbeats 5000000 in
/-- One ambient-variable visit consumes the next header tag, advances
the runtime query, emits exactly the selected group's cycle and
increments the marker iff that group is nonempty. All scratch ports
are restored, so the same measured command can be iterated. -/
theorem visitVariable_eval (d : Data) (words acc : List (List Bool)) (j k B : Nat)
    (hj : j ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hheader : d.stacks 11 = Encoding.encodeNat k)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hs : variableScratch d) :
    ∃ t e, t ≤ 1100*(B+1)*(words.length+1) ∧
      Eval visitVariable t d e ∧
      e.stacks 9 = Encoding.encodeList id
        ((cycleWords (groupWords (Encoding.encodeNat j) words 0)).reverse++acc) ∧
      e.stacks 22 = (if (groupWords (Encoding.encodeNat j) words 0).isEmpty
        then d.stacks 22 else true::d.stacks 22) ∧
      e.stacks 10 = Encoding.encodeList id words ∧
      e.stacks 12 = Encoding.encodeNat (j+1) ∧
      e.stacks 11 = variableCursor k ∧ e.regs 8 = decide (0 < k) ∧
      variableScratch e ∧
      (∀ p : Fin 32, p ≠ 9 → p ≠ 11 → p ≠ 12 → p ≠ 22 → e.stacks p = d.stacks p) := by
  let group := groupWords (Encoding.encodeNat j) words 0
  obtain ⟨hp,a,htp,hpRun,has,har⟩ := variablePrefix_eval d words j B hj hl hw horig hq hs
  obtain ⟨hgl,hgw⟩ := groupWords_sizes (Encoding.encodeNat j) words 0 B (by omega)
  have ha21 : a.stacks 21 = Encoding.encodeList id group++[] := by
    simp [has,group]
  have ha9 : a.stacks 9 = Encoding.encodeList id acc := by simp [has,hrows]
  have hsa : groupScratch a := by
    intro p h
    have hp21 : p ≠ 21 := by
      rcases h with h|h|h|h|h|h|h <;> subst p <;> decide
    rw [has,Function.update_of_ne hp21]
    exact variableScratch_group d hs p h
  obtain ⟨tg,b,htg,hgroup,hb9,hb21,hb22,hbf,hbr⟩ :=
    emitGroup_eval a group acc [] (2*B+1) hgw ha21 ha9 hsa
  have hb12 : b.stacks 12 = Encoding.encodeNat j :=
    (hbf 12 (by decide) (by decide) (by decide)).trans (by simp [has,hq])
  have hb11 : b.stacks 11 = Encoding.encodeNat k :=
    (hbf 11 (by decide) (by decide) (by decide)).trans (by simp [has,hheader])
  let c := pushed b 12 true
  have hc : Eval (mark 12) 2 b c := writeBit_eval b 12 true
  have hc11 : c.stacks 11 = Encoding.encodeNat k := by simp [c,pushed,hb11]
  let e := poppedVariableTag c k
  have he := nextVariableTag_eval c k hc11
  have htail := hgroup.seq (hc.seq (he.seq (.base (.skip _))))
  have hall : Eval visitVariable (hp+(tg+(2+(1+0)))) d e := by
    unfold visitVariable
    apply sequence_append_eval
      [copy 10 13 17,copy 12 17 29,move 17 15,seed 18,seed 19,groupProducer,
        clear 15,clear 18,seed 21,reverseRecordsAt groupReversePorts]
      [emitGroup,mark 12,nextVariableTag] hpRun htail
  refine ⟨_,e,?_,hall,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hcoef : 60*(2*(2*B+1)+4)+1 ≤ 361*(B+1) := by omega
    have hcost := Nat.mul_le_mul hcoef hgl
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega
  · simpa [e,poppedVariableTag,c,pushed,group] using hb9
  · have ha22 : a.stacks 22 = d.stacks 22 := by simp [has]
    simpa [e,poppedVariableTag,c,pushed,ha22,group] using hb22
  · have h := (hbf 10 (by decide) (by decide) (by decide)).trans
      (show a.stacks 10 = Encoding.encodeList id words by simp [has,horig])
    simpa [e,poppedVariableTag,c,pushed] using h
  · simp [e,poppedVariableTag,c,pushed,hb12,Encoding.encodeNat,List.replicate_succ]
  · simp [e,poppedVariableTag]
  · simp [e,poppedVariableTag,readRegs]
  · intro p h
    by_cases hp21 : p = 21
    · subst p; simpa [e,poppedVariableTag,c,pushed] using hb21
    have hp9 : p ≠ 9 := by intro he; subst p; simp at h
    have hp22 : p ≠ 22 := by intro he; subst p; simp at h
    have hp11 : p ≠ 11 := by intro he; subst p; simp at h
    have hp12 : p ≠ 12 := by intro he; subst p; simp at h
    have h' := (hbf p hp9 hp21 hp22).trans
      (show a.stacks p = d.stacks p by simp [has,hp21])
    simpa [e,poppedVariableTag,c,pushed,hp11,hp12,hs p h] using h'
  · intro p hp9 hp11 hp12 hp22
    by_cases hp21 : p = 21
    · subst p; simpa [e,poppedVariableTag,c,pushed,hs 21 (by decide)] using hb21
    have h' := (hbf p hp9 hp21 hp22).trans
      (show a.stacks p = d.stacks p by simp [has,hp21])
    simpa [e,poppedVariableTag,c,pushed,hp11,hp12] using h'

/-- Mathematical list of emitted cycles for successive ambient variables.
The input list is the actual source-order original-ID word. -/
def variableCycles (words : List (List Bool)) : Nat → Nat → List (List Bool)
  | _,0 => []
  | j,k+1 => cycleWords (groupWords (Encoding.encodeNat j) words 0) ++
      variableCycles words (j+1) k

def usedMarks (words : List (List Bool)) : Nat → Nat → List Bool
  | _,0 => []
  | j,k+1 =>
    (if (groupWords (Encoding.encodeNat j) words 0).isEmpty then [] else [true]) ++
      usedMarks words (j+1) k

set_option maxHeartbeats 5000000 in
/-- The complete actual ambient loop. It visits exactly k successive
variables, including variables with no copies. The same trace returns
the physical reverse row accumulator and the terminated unary used
marker word, with no extra group input. -/
theorem variableLoop_eval (d : Data) (words acc : List (List Bool)) (j k B : Nat)
    (hj : j+k ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hheader : d.stacks 11 = variableCursor k)
    (htag : d.regs 8 = decide (0 < k))
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hs : variableScratch d) :
    ∃ t e, t ≤ (1100*(B+1)*(words.length+1)+1)*k+1 ∧
      Eval (.while 8 visitVariable) t d e ∧
      e.stacks 9 = Encoding.encodeList id ((variableCycles words j k).reverse++acc) ∧
      e.stacks 22 = (usedMarks words j k).reverse++d.stacks 22 ∧
      e.stacks 10 = Encoding.encodeList id words ∧
      e.stacks 12 = Encoding.encodeNat (j+k) ∧
      e.stacks 11 = [] ∧ e.regs 8 = false ∧ variableScratch e ∧
      (∀ p : Fin 32, p ≠ 9 → p ≠ 11 → p ≠ 12 → p ≠ 22 → e.stacks p = d.stacks p) := by
  induction k generalizing d j acc with
  | zero =>
    have hf : d.regs 8 = false := htag
    refine ⟨1,d,by simp,Eval.while_false hf,?_,?_,horig,?_,hheader,hf,hs,?_⟩
    · simpa [variableCycles] using hrows
    · simp [usedMarks]
    · simpa using hq
    · intros; rfl
  | succ k ih =>
    let group := groupWords (Encoding.encodeNat j) words 0
    let acc' := (cycleWords group).reverse++acc
    have ht : d.regs 8 = true := by simpa using htag
    obtain ⟨t,a,hta,ha,ha9,ha22,ha10,ha12,ha11,ha8,has,haf⟩ :=
      visitVariable_eval d words acc j k B (by omega) hl hw horig hq hheader hrows hs
    obtain ⟨u,e,htu,he,he9,he22,he10,he12,he11,he8,hes,hef⟩ :=
      ih a (j+1) acc' (by omega) ha10 ha12 ha11 ha8 ha9 has
    refine ⟨t+u+1,e,?_,Eval.while_true ht ha he,?_,?_,he10,?_,he11,he8,hes,?_⟩
    · simp only [Nat.mul_succ]; omega
    · simpa only [variableCycles,List.reverse_append,List.append_assoc,acc',group] using he9
    · rw [he22,ha22]
      by_cases h : group.isEmpty
      · simp [usedMarks,group,h]
      · simp [usedMarks,group,h,List.reverse_append,List.append_assoc]
    · rw [he12]
      congr 1
      omega
    · intro p h9 h11 h12 h22
      exact (hef p h9 h11 h12 h22).trans (haf p h9 h11 h12 h22)

#print axioms visitVariable_eval
#print axioms variableLoop_eval


/-! Exact input/output composition. All the following estimates refer to
the original fixed command. No host-side reduction or uncharged record
generation is inserted. -/
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

def originalRecords {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) : List (List Bool) :=
  F.flatten.map originalWord

private theorem originalRecords_sizes {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B) :
    (originalRecords F).length = F.flatten.length ∧
    ∀ w ∈ originalRecords F, w.length ≤ B+1 := by
  refine ⟨by simp [originalRecords],?_⟩
  intro w hw
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  unfold originalWord
  rw [Encoding.length_encodeNat]
  have := l.variable.isLt
  omega

set_option maxHeartbeats 5000000 in
private theorem rowProducer_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (d : Data) (B : Nat) (hn : n ≤ B) (hq : F.flatten.length ≤ B)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = [])
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = [false]) (h6 : d.stacks 6 = [false])
    (h7 : d.stacks 7 = Encoding.encodeList rawRow F)
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = [false]) :
    ∃ t e, t ≤ 302*(B+1)*(F.flatten.length+F.length)+3 ∧
      Eval rowProducer t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update (Function.update d.stacks 2
          (List.replicate (2*F.flatten.length) true))
          6 (Encoding.encodeList id (originalRecords F).reverse))
          7 []) 9 (Encoding.encodeList id (numberedRows F 0).reverse) := by
  let reg := regs 3 (by decide)
  let a := state10 (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] [] [] [false] [false]
    (Encoding.encodeList rawRow F) [] [false]
  have ha : projectState reg rowPorts d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
  obtain ⟨t,z,ht,h⟩ := OccurrenceProducer.visitFormula_polynomial F 0
    (d.regs 0) (d.regs 1) (d.regs 2) [] [] [] B hn (by omega)
  simp only [List.append_nil,Nat.zero_add,Nat.mul_zero,List.replicate_zero] at h
  let b := state10 false true z [] [] (List.replicate (2*F.flatten.length) true) [] []
    [false] (Encoding.encodeList id (originalRecords F).reverse) [] []
    (Encoding.encodeList id (numberedRows F 0).reverse)
  have tr := compiled_halt_trace h 7 9
  change Trace (compiled OccurrenceProducer.visitFormula 7 9) _
    (a.withPC (some (compiled OccurrenceProducer.visitFormula 7 9).entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg rowPorts d b
  have he := eval_call_from_state (compiled OccurrenceProducer.visitFormula 7 9)
    reg rowPorts d reg.injective rowPorts.injective tr
  refine ⟨t+1,e,by omega,he,?_⟩
  funext j
  by_cases hin : ∃ k, rowPorts k = j
  · obtain ⟨k,rfl⟩ := hin
    rw [embedState_stack reg rowPorts d b rowPorts.injective]
    fin_cases k <;>
      simp [b,state10,rowPorts,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,Fin.castLEEmb]
  · rw [embedState_stack_frame reg rowPorts d b j hin]
    have h2' : j ≠ 2 := by intro h; subst j; exact hin ⟨2,rfl⟩
    have h6' : j ≠ 6 := by intro h; subst j; exact hin ⟨6,rfl⟩
    have h7' : j ≠ 7 := by intro h; subst j; exact hin ⟨7,rfl⟩
    have h9' : j ≠ 9 := by intro h; subst j; exact hin ⟨9,rfl⟩
    simp [h2',h6',h7',h9']

private def setupCommand : Code :=
  sequence [seed 5,seed 6,seed 9,rowProducer,seed 10,
    reverseRecordsAt originalsReversePorts,seed 12,seed 22,nextVariableTag]

private def finishCommand : Code :=
  sequence [seed 31,reverseRecordsAt rowsReversePorts,clear 5,clear 12]

set_option maxHeartbeats 5000000 in
/-- The raw body and ambient header alone suffice for the initial
boundary. All rows, identifiers, the occurrence counter, initial query
and marker terminator are physically produced. -/
theorem setup_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (B : Nat) (hn : n ≤ B) (hq : F.flatten.length ≤ B) :
    ∃ t e, t ≤ 500*(B+1)*(F.flatten.length+F.length+1) ∧
      Eval setupCommand t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 9 = Encoding.encodeList id (numberedRows F 0).reverse ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 12 = Encoding.encodeNat 0 ∧ e.stacks 11 = variableCursor n ∧
      e.regs 8 = decide (0 < n) ∧ e.stacks 22 = [false] ∧
      e.stacks 5 = [false] ∧ e.stacks 31 = [] ∧ e.stacks 17 = [] ∧
      variableScratch e := by
  let d := inputState n (Encoding.encodeList rawRow F)
  let a := pushed d 5 false
  let b := pushed a 6 false
  let c := pushed b 9 false
  have ha := writeBit_eval d 5 false
  have hb := writeBit_eval a 6 false
  have hc := writeBit_eval b 9 false
  obtain ⟨tr,u,htr,hr,hus⟩ := rowProducer_eval F c B hn hq
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
    (by simp [c,b,a,pushed,d,inputState])
  let v := pushed u 10 false
  have hv := writeBit_eval u 10 false
  obtain ⟨ts,w,hts,hw,hws,hwr⟩ := reverseAt_eval originalsReversePorts v
    (originalRecords F).reverse [] []
    (by simp [v,pushed,hus])
    (by simp [v,pushed,hus,c,b,a,d,inputState])
    (by simp [v,pushed,hus,c,b,a,d,inputState])
  change w.stacks = Function.update (Function.update v.stacks 6 []) 10
    (Encoding.encodeList id ((originalRecords F).reverse.reverse++[])) at hws
  simp only [List.reverse_reverse,List.append_nil] at hws
  let x := pushed w 12 false
  let y := pushed x 22 false
  have hx := writeBit_eval w 12 false
  have hy := writeBit_eval x 22 false
  have hy11 : y.stacks 11 = Encoding.encodeNat n := by
    simp [y,x,pushed,hws,v,hus,c,b,a,d,inputState]
  let e := poppedVariableTag y n
  have he := nextVariableTag_eval y n hy11
  have hall := ha.seq (hb.seq (hc.seq (hr.seq (hv.seq (hw.seq (hx.seq
    (hy.seq (he.seq (.base (.skip _))))))))))
  refine ⟨_,e,?_,hall,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨hlen,hsizes⟩ := originalRecords_sizes F hn
    have hrev := reverseCost_le (originalRecords F).reverse (B+1)
      (by intro w hw; exact hsizes w (by simpa using hw))
    simp only [List.length_reverse,hlen] at hrev
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
    omega
  all_goals try simp [e,poppedVariableTag,y,x,pushed,hws,v,hus,c,b,a,d,inputState,
    readRegs,Encoding.encodeNat]
  · intro j hj
    have h9 : j ≠ 9 := by intro h; subst j; simp at hj
    have h10 : j ≠ 10 := by intro h; subst j; simp at hj
    have h11 : j ≠ 11 := by intro h; subst j; simp at hj
    have h12 : j ≠ 12 := by intro h; subst j; simp at hj
    have h22 : j ≠ 22 := by intro h; subst j; simp at hj
    have h6 : j ≠ 6 := by intro h; subst j; simp at hj
    have h7 : j ≠ 7 := by intro h; subst j; simp at hj
    have h5 : j ≠ 5 := by intro h; subst j; simp at hj
    have h2 : j ≠ 2 := by intro h; subst j; simp at hj
    simp [e,poppedVariableTag,y,x,pushed,hws,v,hus,c,b,a,d,inputState,
      h9,h10,h11,h12,h22,h6,h7,h5,h2]

set_option maxHeartbeats 3000000 in
/-- Final physical stable reversal and cleanup. The exact trace is
bounded by the serialized record-list cost and current query width. -/
theorem finish_eval (d : Data) (records : List (List Bool))
    (h9 : d.stacks 9 = Encoding.encodeList id records.reverse)
    (h31 : d.stacks 31 = []) (h17 : d.stacks 17 = [])
    (h5 : d.stacks 5 = [false]) (h12 : d.stacks 12 = Encoding.encodeNat 0 ∨
      ∃ n : Nat, d.stacks 12 = Encoding.encodeNat n) :
    ∃ t e, t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records.reverse+
      2*(d.stacks 12).length+10 ∧ Eval finishCommand t d e ∧
      e.stacks 31 = Encoding.encodeList id records ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 31 → j ≠ 5 → j ≠ 12 → e.stacks j = d.stacks j) := by
  let a := pushed d 31 false
  have ha := writeBit_eval d 31 false
  obtain ⟨t,b,ht,hb,hbs,hbr⟩ := reverseAt_eval rowsReversePorts a records.reverse [] []
    (by simp [a,pushed,h9]) (by simp [a,pushed,h31]) (by simp [a,pushed,h17])
  change b.stacks = Function.update (Function.update a.stacks 9 []) 31
    (Encoding.encodeList id (records.reverse.reverse++[])) at hbs
  simp only [List.reverse_reverse,List.append_nil] at hbs
  let c := cleared b 5
  let e := cleared c 12
  have hc := clear_eval b 5
  have he := clear_eval c 12
  have hbl : b.stacks 5 = [false] := by simp [hbs,a,pushed,h5]
  have hcl : c.stacks 12 = d.stacks 12 := by simp [c,cleared,clearStacks,hbs,a,pushed]
  refine ⟨_,e,?_,ha.seq (hb.seq (hc.seq (he.seq (.base (.skip _))))),?_,?_⟩
  · rw [hbl,hcl]
    simp only [List.length_singleton]
    omega
  · simp [e,c,cleared,clearStacks,hbs]
  · intro j h9 h31 h5 h12
    simp [e,c,cleared,clearStacks,hbs,a,pushed,h9,h31,h5,h12]

#print axioms setup_eval
#print axioms finish_eval


private theorem edgeWord_length (a b : List Bool) :
    (edgeWord a b).length = 2*a.length+2*b.length+7 := by
  unfold edgeWord
  rw [Encoding.length_encodeList_cons,Encoding.length_encodeList_cons]
  simp only [id_eq,List.length_cons,Encoding.encodeList,List.length_singleton]
  omega

private theorem pathEdges_sizes (a : List Bool) (ws : List (List Bool)) (W : Nat)
    (ha : a.length ≤ W) (hw : ∀ w ∈ ws, w.length ≤ W) :
    (pathEdges a ws).length = ws.length ∧
      ∀ w ∈ pathEdges a ws, w.length ≤ 4*W+7 := by
  induction ws generalizing a with
  | nil => simp [pathEdges]
  | cons b ws ih =>
    have hb := hw b (by simp)
    obtain ⟨hl,hs⟩ := ih b hb (fun w h => hw w (by simp [h]))
    refine ⟨by simp [pathEdges,hl],?_⟩
    intro w h
    simp only [pathEdges,List.mem_cons] at h
    rcases h with rfl | h
    · rw [edgeWord_length]; omega
    · exact hs w h

private theorem cycleWords_sizes (ws : List (List Bool)) (W : Nat)
    (hw : ∀ w ∈ ws, w.length ≤ W) :
    (cycleWords ws).length ≤ ws.length ∧
      ∀ w ∈ cycleWords ws, w.length ≤ 4*W+7 := by
  cases ws with
  | nil => simp [cycleWords]
  | cons a ws =>
    cases ws with
    | nil => simp [cycleWords]
    | cons b ws =>
      have ha := hw a (by simp)
      obtain ⟨hl,hs⟩ := pathEdges_sizes a (b::ws) W ha (fun w h => hw w (by simp [h]))
      refine ⟨by simp [cycleWords,hl],?_⟩
      intro w h
      simp only [cycleWords,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact hs w h
      · rw [edgeWord_length]
        have he := hw (pathEnd a (b::ws)) (pathEnd_mem a (b::ws))
        omega

private theorem variableCycles_sizes (words : List (List Bool)) (j k B : Nat)
    (hl : words.length ≤ B) :
    (variableCycles words j k).length ≤ k*words.length ∧
      ∀ w ∈ variableCycles words j k, w.length ≤ 8*B+11 := by
  induction k generalizing j with
  | zero => simp [variableCycles]
  | succ k ih =>
    obtain ⟨hg,hw⟩ := groupWords_sizes (Encoding.encodeNat j) words 0 B (by omega)
    obtain ⟨hc,hcword⟩ := cycleWords_sizes _ (2*B+1) hw
    obtain ⟨ht,htword⟩ := ih (j+1)
    refine ⟨?_,?_⟩
    · simp only [variableCycles,List.length_append,Nat.succ_mul]
      omega
    · intro w h
      simp only [variableCycles,List.mem_append] at h
      rcases h with h|h
      · have := hcword w h; omega
      · exact htword w h

/-- A single conservative polynomial bounds the final reversal even
without exploiting disjointness of the groups. The degree-four
estimate is intentionally loose; no optimized constants are needed
for the subexponential theorem. -/
private theorem finalReversal_polynomial {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B)
    (hsize : F.flatten.length+F.length ≤ B) :
    4+RecordPrograms.budget (fun bits => 5*bits.length+12)
      (numberedRows F 0++variableCycles (originalRecords F) 0 n).reverse
      ≤ 300*(B+1)^4 := by
  let X := B+1
  let rows := numberedRows F 0
  let cycles := variableCycles (originalRecords F) 0 n
  obtain ⟨hr,hrw⟩ := OccurrenceProducer.numberedRows_sizes F 0 (by omega : 0+F.flatten.length ≤ B)
  obtain ⟨ho,how⟩ := originalRecords_sizes F hn
  obtain ⟨hc,hcw⟩ := variableCycles_sizes (originalRecords F) 0 n B (by omega)
  have hlc : cycles.length ≤ B*B := by
    exact hc.trans (Nat.mul_le_mul hn (by omega))
  have hlr : rows.length ≤ B := by dsimp [rows]; omega
  have hl : (rows++cycles).length ≤ X^2 := by
    simp only [List.length_append]
    dsimp [X]
    nlinarith
  have hrow : 1+(4*(B+1)+2)*B ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hcycle : 8*B+11 ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hw : ∀ w ∈ (rows++cycles).reverse, w.length ≤ 20*X^2 := by
    intro w h
    have hm : w ∈ rows++cycles := by simpa using h
    rcases List.mem_append.mp hm with h|h
    · exact (hrw w h).trans hrow
    · exact (hcw w h).trans hcycle
  have hrev := reverseCost_le (rows++cycles).reverse (20*X^2) hw
  rw [List.length_reverse] at hrev
  have hmul := Nat.mul_le_mul_left (11*(20*X^2)+19) hl
  have hpow : 4+(11*(20*X^2)+19)*X^2 ≤ 300*X^4 := by
    have hx : 1 ≤ X := by dsimp [X]; omega
    have hx2 : 1 ≤ X^2 := by exact Nat.one_le_pow _ _ (by omega)
    have hsq : X^2 ≤ X^4 := Nat.pow_le_pow_right (by omega : 0 < X) (by decide)
    have h1 : 1 ≤ X^4 := hx2.trans hsq
    have he : (11*(20*X^2)+19)*X^2 = 220*X^4+19*X^2 := by
      rw [Nat.add_mul, ← Nat.mul_assoc]
      change (220*X^2)*X^2+19*X^2 = _
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [he]
    omega
  exact hrev.trans ((Nat.add_le_add_left hmul 4).trans hpow)

private theorem startupLoopFinish_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (B : Nat) (hn : n ≤ B) (hsize : F.flatten.length+F.length ≤ B) :
    ∃ t e, t ≤ 3000*(B+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = Encoding.encodeList id
        (numberedRows F 0++variableCycles (originalRecords F) 0 n) ∧
      e.stacks 22 = (usedMarks (originalRecords F) 0 n).reverse++[false] ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) := by
  obtain ⟨ts,a,hs,ha,ha9,ha10,ha2,ha12,ha11,ha8,ha22,ha5,ha31,ha17,has⟩ :=
    setup_eval F B hn (by omega)
  obtain ⟨hol,how⟩ := originalRecords_sizes F hn
  obtain ⟨tl,b,hl,hb,hb9,hb22,hb10,hb12,hb11,hb8,hbs,hbf⟩ :=
    variableLoop_eval a (originalRecords F) (numberedRows F 0).reverse 0 n B
      (by omega) (by omega) how ha10 ha12 ha11 ha8 ha9 has
  let records := numberedRows F 0++variableCycles (originalRecords F) 0 n
  have hb9' : b.stacks 9 = Encoding.encodeList id records.reverse := by
    simpa [records,List.reverse_append] using hb9
  obtain ⟨tf,e,hf,he,he31,hef⟩ := finish_eval b records hb9'
    ((hbf 31 (by decide) (by decide) (by decide) (by decide)).trans ha31)
    ((hbf 17 (by decide) (by decide) (by decide) (by decide)).trans ha17)
    ((hbf 5 (by decide) (by decide) (by decide) (by decide)).trans ha5)
    (Or.inr ⟨n,by simpa using hb12⟩)
  have hwhole : Eval command (ts+(tl+tf))
      (inputState n (Encoding.encodeList rawRow F)) e := by
    unfold command
    apply sequence_append_eval
      [seed 5,seed 6,seed 9,rowProducer,seed 10,reverseRecordsAt originalsReversePorts,
        seed 12,seed 22,nextVariableTag]
      [.while 8 visitVariable,seed 31,reverseRecordsAt rowsReversePorts,clear 5,clear 12]
      ha
    exact hb.seq he
  refine ⟨_,e,?_,hwhole,he31,?_,?_,?_⟩
  · let X := B+1
    have hx : 0 < X := by dsimp [X]; omega
    have hs' : ts ≤ 500*X^2 := by
      have hh := Nat.mul_le_mul_left (500*X) (show F.flatten.length+F.length+1 ≤ X by dsimp [X]; omega)
      calc
        ts ≤ 500*X*(F.flatten.length+F.length+1) := hs
        _ ≤ 500*X*X := hh
        _ = _ := by ring
    have hl' : tl ≤ 1102*X^3 := by
      have hq : (originalRecords F).length+1 ≤ X := by dsimp [X]; omega
      have h1 := Nat.mul_le_mul_left (1100*X) hq
      have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (show n ≤ X by dsimp [X]; omega)
      have hx2 : 1 ≤ X^2 := by exact Nat.one_le_pow _ _ hx
      have hxp : X ≤ X^3 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 3)
      change tl ≤ 1102*X^3
      calc
        tl ≤ (1100*X*((originalRecords F).length+1)+1)*n+1 := hl
        _ ≤ (1100*X*X+1)*X+1 := Nat.add_le_add_right h2 1
        _ ≤ _ := by nlinarith
    have hr := finalReversal_polynomial F hn hsize
    have hwidth : (b.stacks 12).length ≤ X := by
      rw [hb12,Encoding.length_encodeNat,Nat.zero_add]
      dsimp [X]; omega
    have hf' : tf ≤ 300*X^4+2*X+10 := by
      change tf ≤ _
      omega
    have hX2 : X^2 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
    have hX3 : X^3 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
    have hX1 : X ≤ X^4 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 4)
    have hX0 : 1 ≤ X^4 := by exact Nat.one_le_pow _ _ hx
    change ts+(tl+tf) ≤ 3000*X^4
    omega
  · exact (hef 22 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hb22,ha22])
  · exact (hef 2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hbf 2 (by decide) (by decide) (by decide) (by decide)).trans ha2)
  · exact (hef 10 (by decide) (by decide) (by decide) (by decide)).trans hb10

/-- One fixed command runs on the actual raw body and unary header with
a polynomial bound in their physical length, and produces all four
outputs on that same execution. The semantic bridge to Reduction.reduce
is below; the command itself never evaluates that specification. -/
theorem command_polynomial {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ t e, t ≤ 3000*(L+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = Encoding.encodeList id
        (numberedRows F 0++variableCycles (originalRecords F) 0 n) ∧
      e.stacks 22 = (usedMarks (originalRecords F) 0 n).reverse++[false] ∧
      e.stacks 2 = List.replicate (2*F.flatten.length) true ∧
      e.stacks 10 = Encoding.encodeList id (originalRecords F) := by
  let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
  have hbody := OccurrenceProducer.rawBody_counts_le F
  have hL : n+F.flatten.length+F.length ≤ L := by
    dsimp [L]
    rw [Encoding.length_encodeNat]
    omega
  exact startupLoopFinish_eval F L (by omega) (by omega)

#print axioms command_polynomial


/-! Semantic boundary: identify the physically emitted records with the
already established occurrence reduction, rather than prove a different
reducer correct. -/
open GIR.Counting GIR.Algebra GIR.Scheme

def sourceFormula {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) : Formula :=
  F.map (List.map fun l => (l.variable.val,l.positive))

def encodeLiteral (l : Literal) : List Bool :=
  Encoding.encodeNat (2*l.1+if l.2 then 1 else 0)

def encodeRow (row : List Literal) : List Bool :=
  Encoding.encodeList encodeLiteral row

def encodeFormula (f : Formula) : List Bool :=
  Encoding.encodeList encodeRow f

private theorem sourceFormula_originals {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    (sourceFormula F).flatten.map Prod.fst = F.flatten.map (fun l => l.variable.val) := by
  induction F with
  | nil => rfl
  | cons row F ih =>
    change ((row.map (fun l => (l.variable.val,l.positive)))++
      (sourceFormula F).flatten).map Prod.fst =
      (row++F.flatten).map (fun l => l.variable.val)
    simp only [List.map_append,List.map_map,Function.comp_def,ih]

private theorem sourceFormula_originalRecords {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    originalRecords F = ((sourceFormula F).flatten.map Prod.fst).map Encoding.encodeNat := by
  rw [sourceFormula_originals,List.map_map] <;> rfl

private theorem numberedWords_encode {n : Nat} (row : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) :
    OccurrenceProducer.numberedWords row i =
      (row.zipIdx i).map (fun p => encodeLiteral (p.2,p.1.positive)) := by
  induction row generalizing i with
  | nil => rfl
  | cons l row ih =>
    simp only [OccurrenceProducer.numberedWords,List.zipIdx_cons,List.map_cons,
      OccurrenceProducer.numberedWord,encodeLiteral,ih]

private theorem zipIdx_lift {α : Type} (f : α → Literal) (row : List α) (i : Nat) :
    ((row.map f).zipIdx i) = (row.zipIdx i).map (fun p => (f p.1,p.2)) := by
  induction row generalizing i with
  | nil => rfl
  | cons l row ih => simp only [List.map_cons,List.zipIdx_cons,ih]

private theorem numberRow_shift (row : List Literal) (i : Nat) :
    (row.zipIdx.map fun p => (i+p.2,p.1.2)) =
      (row.zipIdx i).map (fun p => (p.2,p.1.2)) := by
  have h := List.map_snd_add_zipIdx_eq_zipIdx (l := row) (n := i) (k := 0)
  rw [Nat.add_zero] at h
  rw [← h]
  simp [List.map_map,Function.comp_def,Nat.add_comm]

private theorem encodeRow_map (row : List Literal) :
    encodeRow row = Encoding.encodeList id (row.map encodeLiteral) := by
  induction row with
  | nil => rfl
  | cons l row ih =>
    change true :: (Encoding.frame (encodeLiteral l) ++ encodeRow row) = _
    rw [ih]
    rfl

theorem numberedRows_reduce {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (i : Nat) :
    numberedRows F i = (GIR.SAT.Occurrence.numberRows (sourceFormula F) i).map encodeRow := by
  induction F generalizing i with
  | nil => rfl
  | cons row F ih =>
    simp only [numberedRows,sourceFormula,List.map_cons,GIR.SAT.Occurrence.numberRows,
      List.length_map,numberRow_shift]
    rw [← sourceFormula,← ih]
    congr 1
    unfold OccurrenceProducer.numberedRow
    rw [numberedWords_encode,encodeRow_map,zipIdx_lift,List.map_map,List.map_map] <;> rfl

/-- Exact group record order, including repeated original identifiers.
A query comparison is precisely equality of the original variable,
by injectivity of the actual unary representation. -/
theorem groupWords_reduce (orig : List Nat) (v i : Nat) :
    groupWords (Encoding.encodeNat v) (orig.map Encoding.encodeNat) i =
      ((orig.zipIdx i).filter (fun p => p.1 == v)).map
        (fun p => Encoding.encodeNat (2*p.2)) := by
  induction orig generalizing i with
  | nil => rfl
  | cons a orig ih =>
    by_cases h : a = v
    · subst a
      simp [groupWords,List.zipIdx_cons,ih]
    · have he : Encoding.encodeNat a ≠ Encoding.encodeNat v :=
        fun e => h (Encoding.encodeNat_injective e)
      simp [groupWords,List.zipIdx_cons,h,he,ih]

private def evenWord (i : Nat) : List Bool := Encoding.encodeNat (2*i)

private theorem groupWords_copyGroup (orig : List Nat) (j : Nat) :
    groupWords (Encoding.encodeNat j) (orig.map Encoding.encodeNat) 0 =
      (GIR.SAT.Occurrence.copyGroup orig j).map evenWord := by
  rw [groupWords_reduce]
  unfold GIR.SAT.Occurrence.copyGroup
  rw [List.map_map] <;> rfl

private theorem edgeWord_encode (a b : Nat) :
    edgeWord (evenWord a) (evenWord b) = encodeRow [(a,false),(b,true)] := by
  have he : true::Encoding.encodeNat (2*b) = Encoding.encodeNat (2*b+1) := by
    simp [Encoding.encodeNat,List.replicate_succ]
  simp [edgeWord,evenWord,encodeRow,encodeLiteral,Encoding.encodeList,he]

private theorem path_zip (a z : Nat) (ids : List Nat) :
    pathEdges (evenWord a) (ids.map evenWord) ++
      [edgeWord (pathEnd (evenWord a) (ids.map evenWord)) (evenWord z)] =
      ((a::ids).zip (ids++[z])).map
        (fun p => encodeRow [(p.1,false),(p.2,true)]) := by
  induction ids generalizing a with
  | nil => simp [pathEdges,pathEnd,edgeWord_encode]
  | cons b ids ih =>
    simp only [List.map_cons,pathEdges,pathEnd,List.cons_append,List.zip_cons_cons,
      edgeWord_encode,ih]

theorem cycleWords_reduce (ids : List Nat) :
    cycleWords (ids.map evenWord) = (GIR.SAT.Occurrence.cycle ids).map encodeRow := by
  cases ids with
  | nil => rfl
  | cons a ids =>
    cases ids with
    | nil => rfl
    | cons b ids =>
      simp only [cycleWords,GIR.SAT.Occurrence.cycle,List.map_cons,List.map_map,Function.comp_def]
      exact path_zip a a (b::ids)

theorem variableCycles_reduce (orig : List Nat) (j k : Nat) :
    variableCycles (orig.map Encoding.encodeNat) j k =
      (((List.range' j k).map (GIR.SAT.Occurrence.copyGroup orig)).flatMap GIR.SAT.Occurrence.cycle).map encodeRow := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [variableCycles,List.range'_succ,List.map_cons,List.flatMap_cons,List.map_append]
    rw [groupWords_copyGroup,cycleWords_reduce,ih]

private theorem usedMarks_group (orig : List Nat) (j k : Nat) :
    usedMarks (orig.map Encoding.encodeNat) j k =
      (((List.range' j k).map (GIR.SAT.Occurrence.copyGroup orig)).filter
        (fun g => !g.isEmpty)).map (fun _ => true) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [usedMarks,List.range'_succ,List.map_cons]
    rw [groupWords_copyGroup,List.isEmpty_map,ih]
    cases h : GIR.SAT.Occurrence.copyGroup orig j <;> simp [h]

private theorem usedMarks_reverse (words : List (List Bool)) (j k : Nat) :
    (usedMarks words j k).reverse = usedMarks words j k := by
  have h : ∃ m : Nat, usedMarks words j k = List.replicate m true := by
    induction k generalizing j with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih (j+1)
      by_cases he : (groupWords (Encoding.encodeNat j) words 0).isEmpty
      · exact ⟨m,by simp [usedMarks,he,hm]⟩
      · exact ⟨m+1,by simp [usedMarks,he,hm,List.replicate_succ]⟩
  obtain ⟨m,hm⟩ := h
  rw [hm,List.reverse_replicate]

private theorem encodeFormula_map (f : Formula) :
    encodeFormula f = Encoding.encodeList id (f.map encodeRow) := by
  induction f with
  | nil => rfl
  | cons row f ih =>
    change true :: (Encoding.frame (encodeRow row) ++ encodeFormula f) = _
    rw [ih]
    rfl

/-- The one execution now has the exact four outputs specified by the
existing reference reduction and marker boundary, with the same
physical input-length polynomial. -/
theorem reduction_execution {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let f := sourceFormula F
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ t e, t ≤ 3000*(L+1)^4 ∧
      Eval command t (inputState n (Encoding.encodeList rawRow F)) e ∧
      e.stacks 31 = encodeFormula (GIR.SAT.Occurrence.reduce n f).formula ∧
      e.stacks 22 = UnusedHeaderBoundary.markers n f++[false] ∧
      e.stacks 2 = List.replicate (2*(GIR.SAT.Occurrence.reduce n f).n) true ∧
      e.stacks 10 = Encoding.encodeList Encoding.encodeNat (GIR.SAT.Occurrence.reduce n f).originals := by
  let f := sourceFormula F
  let orig := f.flatten.map Prod.fst
  obtain ⟨t,e,ht,he,h31,h22,h2,h10⟩ := command_polynomial F
  have horig : originalRecords F = orig.map Encoding.encodeNat := sourceFormula_originalRecords F
  refine ⟨t,e,ht,he,?_,?_,?_,?_⟩
  · rw [h31,numberedRows_reduce,horig,variableCycles_reduce,← List.range_eq_range',
      ← List.map_append,← encodeFormula_map]
    exact congrArg encodeFormula (GIR.SAT.Occurrence.reduce_formula_copyGroups n f).symm
  · rw [h22,usedMarks_reverse,horig,usedMarks_group,← List.range_eq_range']
    rfl
  · rw [h2]
    have h := congrArg List.length (sourceFormula_originals F)
    simp only [List.length_map] at h
    change List.replicate (2*F.flatten.length) true = List.replicate (2*orig.length) true
    change f.flatten.length = F.flatten.length at h
    simp only [orig,List.length_map,h]
  · rw [h10,horig]
    change Encoding.encodeList id (orig.map Encoding.encodeNat) = Encoding.encodeList Encoding.encodeNat orig
    induction orig with
    | nil => rfl
    | cons a orig ih =>
      change true :: (Encoding.frame (Encoding.encodeNat a) ++
        Encoding.encodeList id (orig.map Encoding.encodeNat)) =
        true :: (Encoding.frame (Encoding.encodeNat a) ++ Encoding.encodeList Encoding.encodeNat orig)
      rw [ih]

/-- Only the two actual input ports are populated. -/
private theorem inputState_bits (n : Nat) (body : List Bool) :
    stackBits (inputState n body).stacks = (Encoding.encodeNat n).length+body.length := by
  classical
  unfold stackBits
  have h (j : Fin 32) : ((inputState n body).stacks j).length =
      (if j = 7 then body.length else 0)+(if j = 11 then (Encoding.encodeNat n).length else 0) := by
    by_cases h7 : j = 7
    · subst j; simp [inputState]
    by_cases h11 : j = 11
    · subst j; simp [inputState]
    simp [inputState,h7,h11]
  simp only [h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Nat.add_comm]

/-- The existing prefix growth lemma derives the space bound from the
same execution length. There is no separate space-optimized algorithm. -/
theorem reduction_trace_prefix {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    let f := sourceFormula F
    let d := inputState n (Encoding.encodeList rawRow F)
    let L := (Encoding.encodeNat n).length+(Encoding.encodeList rawRow F).length
    ∃ t e, t ≤ 3000*(L+1)^4+1 ∧
      Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      e.stacks 31 = encodeFormula (GIR.SAT.Occurrence.reduce n f).formula ∧
      e.stacks 22 = UnusedHeaderBoundary.markers n f++[false] ∧
      e.stacks 2 = List.replicate (2*(GIR.SAT.Occurrence.reduce n f).n) true ∧
      e.stacks 10 = Encoding.encodeList Encoding.encodeNat (GIR.SAT.Occurrence.reduce n f).originals ∧
      ∀ p c, p ≤ t → Trace program p (d.withPC (some program.entry)) c →
        dataBits c ≤ L + 3000*(L+1)^4+1 := by
  obtain ⟨t,e,ht,he,h31,h22,h2,h10⟩ := reduction_execution F
  refine ⟨t+1,e,by omega,compiled_halt_trace he 7 31,h31,h22,h2,h10,?_⟩
  intro p c hp hc
  have h := trace_dataBits program hc
  change dataBits c ≤ stackBits (inputState n (Encoding.encodeList rawRow F)).stacks + p at h
  rw [inputState_bits] at h
  omega

#print axioms groupWords_reduce
#print axioms cycleWords_reduce
#print axioms numberedRows_reduce
#print axioms reduction_execution
#print axioms reduction_trace_prefix

end GIR.Complexity.OccurrenceReductionMachine
