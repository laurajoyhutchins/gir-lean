import GIR.Complexity.Machine.ProducerControl
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Read a coordinate by a physical unary index into the canonical record
list. The index is consumed, exactly the preceding records are skipped,
and the selected payload is returned in the reader's reverse order.
This is a building block for the row-major prepared-address scan. -/
namespace GIR.Complexity.ProducerIndexedRecord
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl (radixWord)

abbrev Data := State 5 3
abbrev Code := Cmd 5 3

def ports : RecordPrograms.Ports 5 3 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def atom (a : StructuredProgram.Atom 5 3) : Code := .base (.atom a)

def readNext : Code :=
  .seq (atom (.pop 0 0 1)) (RecordPrograms.reader ports)

theorem readNext_eval (d : Data) (bits tail : List Bool)
    (hs : d.stacks 0 = true::(Encoding.frame bits++tail)) (hp : d.stacks 1 = []) :
    ∃ next, Eval readNext (6*bits.length+5) d next ∧
      next.stacks 0 = tail ∧ next.stacks 1 = bits.reverse ∧
      next.stacks 2 = d.stacks 2 ∧ next.regs 3 = d.regs 3 ∧ next.regs 4 = d.regs 4 := by
  let v := d.regs 0
  let p := d.regs 1
  let f := d.regs 2
  have hself := RecordPrograms.state_eq_self ports d v p f
    (true::(Encoding.frame bits++tail)) [] rfl rfl rfl hs hp
  have hpop := RecordPrograms.pop_eval ports d v p f true (Encoding.frame bits++tail) []
  rw [hself] at hpop
  have hread := RecordPrograms.reader_eval ports d bits tail [] true true f
  rw [List.append_nil] at hread
  let next := RecordPrograms.state ports d false true f tail bits.reverse
  have he := hpop.seq hread
  refine ⟨next,?_,RecordPrograms.state_source ports d _ _ _ _ _,
    RecordPrograms.state_payload ports d _ _ _ _ _,?_,?_,?_⟩
  · rw [show 1+(6*bits.length+4) = 6*bits.length+5 by omega] at he
    exact he
  · exact RecordPrograms.state_stack_frame ports d _ _ _ _ _ 2 (by decide) (by decide)
  · exact RecordPrograms.state_register_frame ports d _ _ _ _ _ 3 (by decide) (by decide) (by decide)
  · exact RecordPrograms.state_register_frame ports d _ _ _ _ _ 4 (by decide) (by decide) (by decide)

def clearPayload : Code := .call (StackRoutines.clearProgram 1 0 1)

def skipRecord : Code := .seq readNext clearPayload

theorem skipRecord_eval (d : Data) (bits tail : List Bool)
    (hs : d.stacks 0 = true::(Encoding.frame bits++tail)) (hp : d.stacks 1 = []) :
    ∃ next, Eval skipRecord (8*bits.length+8) d next ∧
      next.stacks 0 = tail ∧ next.stacks 1 = [] ∧ next.stacks 2 = d.stacks 2 ∧
      next.regs 3 = d.regs 3 ∧ next.regs 4 = d.regs 4 := by
  obtain ⟨m,he,hs',hp',hi,h3,h4⟩ := readNext_eval d bits tail hs hp
  let next : Data := ⟨readRegs m.regs 0 1 none,StackRoutines.clearStacks 1 m.stacks⟩
  have hc : Eval clearPayload (2*(m.stacks 1).length+3) m next :=
    .call _ (ListRegisterProgram.clear_run 1 0 1 m.regs m.stacks)
  simp only [hp',List.length_reverse] at hc
  have he' := he.seq hc
  rw [show 6*bits.length+5+(2*bits.length+3) = 8*bits.length+8 by omega] at he'
  refine ⟨next,he',?_,?_,?_,?_,?_⟩
  · exact (StackRoutines.clearStacks_frame 1 0 m.stacks (by decide)).trans hs'
  · exact StackRoutines.clearStacks_src 1 m.stacks
  · exact (StackRoutines.clearStacks_frame 1 2 m.stacks (by decide)).trans hi
  · exact (StackRoutines.readRegs_frame m.regs 0 1 3 none (by decide) (by decide)).trans h3
  · exact (StackRoutines.readRegs_frame m.regs 0 1 4 none (by decide) (by decide)).trans h4

def readIndex : Code := atom (.pop 2 3 4)

theorem readIndex_eval (d : Data) (n : Nat)
    (hi : d.stacks 2 = radixWord n) :
    ∃ next, Eval readIndex 1 d next ∧ next.regs 3 = decide (0<n) ∧
      next.stacks 2 = (radixWord n).tail ∧
      next.stacks 0 = d.stacks 0 ∧ next.stacks 1 = d.stacks 1 := by
  let next := (StructuredProgram.Atom.pop (2 : Fin 3) (3 : Fin 5) 4).eval d
  refine ⟨next,.base (.atom _ _),?_,?_,?_,?_⟩
  · cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,radixWord,List.replicate_succ,hi]
  · cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,radixWord,List.replicate_succ,hi]
  · cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,radixWord,List.replicate_succ,hi]
  · cases n <;> simp (config := {zetaDelta := true})
      [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,
       execInstr,readRegs,radixWord,List.replicate_succ,hi]

def skipLoop : Code := .while 3 (.seq skipRecord readIndex)

def skipCost (pre : List (List Bool)) : Nat :=
  (pre.map fun bits => 8*bits.length+10).sum+1

theorem skipLoop_eval (pre rest : List (List Bool)) (suffix : List Bool) (d : Data)
    (hs : d.stacks 0 = encodeRecords (pre++rest) ++ suffix)
    (hp : d.stacks 1 = []) (hi : d.stacks 2 = (radixWord pre.length).tail)
    (hg : d.regs 3 = decide (0<pre.length)) :
    ∃ next, Eval skipLoop (skipCost pre) d next ∧
      next.stacks 0 = encodeRecords rest ++ suffix ∧ next.stacks 1 = [] ∧
      next.stacks 2 = [] ∧ next.regs 3 = false := by
  induction pre generalizing d with
  | nil =>
    have hg' : d.regs 3 = false := by simpa using hg
    exact ⟨d,.while_false hg',by simpa using hs,hp,by simpa [radixWord] using hi,hg'⟩
  | cons bits pre ih =>
    have hs' : d.stacks 0 = true::(Encoding.frame bits++(encodeRecords (pre++rest)++suffix)) := by
      simpa [Encoding.encodeList,List.append_assoc] using hs
    obtain ⟨m,he,hm0,hm1,hm2,hm3,_⟩ := skipRecord_eval d bits _ hs' hp
    have hm2' : m.stacks 2 = radixWord pre.length := by
      rw [hm2,hi]
      simp [radixWord,List.replicate_succ]
    obtain ⟨a,hread,ha3,ha2,ha0,ha1⟩ := readIndex_eval m pre.length hm2'
    obtain ⟨next,hloop,hn0,hn1,hn2,hn3⟩ := ih a (ha0.trans hm0) (ha1.trans hm1) ha2 ha3
    have hg' : d.regs 3 = true := by simpa using hg
    have h := Eval.while_true hg' (he.seq hread) hloop
    refine ⟨next,?_,hn0,hn1,hn2,hn3⟩
    have hc : (8*bits.length+8+1)+skipCost pre+1 = skipCost (bits::pre) := by
      simp only [skipCost,List.map_cons,List.sum_cons]
      omega
    rw [hc] at h
    exact h

def command : Code := .seq readIndex (.seq skipLoop readNext)

theorem command_eval (pre : List (List Bool)) (selected : List Bool)
    (rest : List (List Bool)) (suffix : List Bool) (d : Data)
    (hs : d.stacks 0 = encodeRecords (pre++selected::rest) ++ suffix)
    (hp : d.stacks 1 = []) (hi : d.stacks 2 = radixWord pre.length) :
    ∃ next, Eval command (1+(skipCost pre+(6*selected.length+5))) d next ∧
      next.stacks 0 = encodeRecords rest ++ suffix ∧
      next.stacks 1 = selected.reverse ∧ next.stacks 2 = [] := by
  obtain ⟨a,he,ha3,ha2,ha0,ha1⟩ := readIndex_eval d pre.length hi
  obtain ⟨b,hloop,hb0,hb1,hb2,_⟩ :=
    skipLoop_eval pre (selected::rest) suffix a (ha0.trans hs) (ha1.trans hp) ha2 ha3
  have hb0' : b.stacks 0 = true::(Encoding.frame selected++(encodeRecords rest++suffix)) := by
    simpa [Encoding.encodeList,List.append_assoc] using hb0
  obtain ⟨next,hr,hn0,hn1,hn2,_,_⟩ := readNext_eval b selected _ hb0' hb1
  exact ⟨next,he.seq (hloop.seq hr),hn0,hn1,hn2.trans hb2⟩

#print axioms readNext_eval
#print axioms skipLoop_eval
#print axioms command_eval
end GIR.Complexity.ProducerIndexedRecord
