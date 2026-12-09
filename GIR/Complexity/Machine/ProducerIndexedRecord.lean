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

/-- Count an actual record list on its disposable traversal copy.
The payload is discarded by the existing clear routine; one true mark
is emitted per record. The parser's tag/present/found controls are
preserved by the callback, so the existing iterator visits every record.
Stack 2 is the unary count consumed by loadSingleton. -/
def countRecord : Code :=
  .seq (.call (StackRoutines.clearProgram 1 3 4))
    (.seq (atom (.set 3 true)) (atom (.push 2 3)))

def countRecords : Code := RecordPrograms.iterate ports countRecord

def CountEffect (_ : List Bool) (a b : Data) : Prop :=
  b.stacks 2 = true :: a.stacks 2

private theorem countRecord_contract :
    RecordPrograms.CallbackContractWith ports countRecord (fun _ => false)
      (fun bits => 2*bits.length+5) (fun _ => True) CountEffect := by
  intro bits tail base _
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  let m : Data := ⟨readRegs d.regs 3 4 none,StackRoutines.clearStacks 1 d.stacks⟩
  let a := (StructuredProgram.Atom.set (3 : Fin 5) true).eval m
  let next := (StructuredProgram.Atom.push (2 : Fin 3) (3 : Fin 5)).eval a
  have hc := ListRegisterProgram.clear_run (r:=5) (s:=3) 1 3 4 d.regs d.stacks
  have hl : (d.stacks 1).length = bits.length := by
    change ((RecordPrograms.state ports base false true false tail bits.reverse).stacks ports.payload).length = _
    rw [RecordPrograms.state_payload,List.length_reverse]
  rw [hl] at hc
  have he : Eval (.call (StackRoutines.clearProgram 1 3 4))
      (2*bits.length+3) d m := .call _ hc
  have hs : Eval (atom (.set 3 true)) 1 m a := .base (.atom _ _)
  have hp : Eval (atom (.push 2 3)) 1 a next := .base (.atom _ _)
  have hself : RecordPrograms.state ports next false true false tail [] = next := by
    apply RecordPrograms.state_eq_self <;>
      simp [next,a,m,d,ports,RecordPrograms.state,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,
        readRegs,StackRoutines.clearStacks]
  have hcount : CountEffect bits base next := by
    simp [CountEffect,next,a,m,d,ports,RecordPrograms.state,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,
      readRegs,StackRoutines.clearStacks]
  refine ⟨2*bits.length+5,next,Nat.le_refl _,trivial,hcount,?_⟩
  rw [hself,show 2*bits.length+5 = (2*bits.length+3)+(1+1) by omega]
  exact he.seq (hs.seq hp)

private theorem countVisits (records : List (List Bool)) (base next : Data)
    (h : RecordPrograms.Visits (fun _ => false) CountEffect records base next) :
    next.stacks 2 = List.replicate records.length true ++ base.stacks 2 := by
  induction h with
  | nil => rfl
  | hit ht _ => cases ht
  | miss _ he _ ih =>
    rw [ih,he]
    simp [List.replicate_succ',List.append_assoc]

private theorem countBudget (records : List (List Bool)) :
    RecordPrograms.budget (fun bits => 2*bits.length+5) records =
      8*(records.map List.length).sum+12*records.length := by
  induction records with
  | nil => rfl
  | cons b bs ih =>
    simp only [RecordPrograms.budget,List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

/-- No precomputed cardinality or radix word: the unary count is built
by actual parsing and writes. The original archive must be retained by
the caller using the existing preserving copy, if it is needed again. -/
theorem countRecords_eval (records : List (List Bool)) (suffix : List Bool) (d : Data)
    (hs : d.stacks 0 = encodeRecords records ++ suffix)
    (hp : d.stacks 1 = []) :
    ∃ n next, Eval countRecords n d next ∧
      n ≤ 3+8*(records.map List.length).sum+12*records.length ∧
      next.stacks 0 = suffix ∧ next.stacks 1 = [] ∧
      next.stacks 2 = List.replicate records.length true ++ d.stacks 2 := by
  obtain ⟨n,b,hn,_,hv,he⟩ := RecordPrograms.iterate_run_with ports countRecord
    (fun _ => false) (fun bits => 2*bits.length+5) (fun _ => True)
    CountEffect countRecord_contract records suffix d trivial
      (d.regs 0) (d.regs 1) (d.regs 2)
  have hself := RecordPrograms.state_eq_self ports d (d.regs 0) (d.regs 1) (d.regs 2)
    (encodeRecords records ++ suffix) [] rfl rfl rfl hs hp
  change Eval countRecords n
    (RecordPrograms.state ports d (d.regs 0) (d.regs 1) (d.regs 2)
      (encodeRecords records ++ suffix) []) _ at he
  rw [hself] at he
  let next := RecordPrograms.state ports b false true (records.any (fun _ => false))
    (RecordPrograms.unread (fun _ => false) records suffix) []
  have hu : RecordPrograms.unread (fun _ => false) records suffix = suffix := by
    induction records with
    | nil => rfl
    | cons bits rest ih => simpa [RecordPrograms.unread] using ih
  refine ⟨n,next,he,?_,?_,?_,?_⟩
  · rw [countBudget] at hn; omega
  · change next.stacks ports.source = _
    rw [RecordPrograms.state_source,hu]
  · exact RecordPrograms.state_payload ports b _ _ _ _ _
  · exact (RecordPrograms.state_stack_frame ports b _ _ _ _ _ 2 (by decide) (by decide)).trans
      (countVisits records d b hv)

#print axioms countRecords_eval

/-- Seed the actual delimiter and prepend one mark per parsed record.
The generated word is directly the singleton radix archive consumed by
loadChoices; no separately supplied count or length word is necessary. -/
def countRadix : Code :=
  .seq (atom (.set 3 false)) (.seq (atom (.push 2 3)) countRecords)

theorem countRadix_eval (records : List (List Bool)) (suffix : List Bool) (d : Data)
    (hs : d.stacks 0 = encodeRecords records ++ suffix)
    (hp : d.stacks 1 = []) (hc : d.stacks 2 = []) :
    ∃ n next, Eval countRadix n d next ∧
      n ≤ 5+8*(records.map List.length).sum+12*records.length ∧
      next.stacks 0 = suffix ∧ next.stacks 1 = [] ∧
      next.stacks 2 = radixWord records.length := by
  let a := (StructuredProgram.Atom.set (3 : Fin 5) false).eval d
  let b := (StructuredProgram.Atom.push (2 : Fin 3) (3 : Fin 5)).eval a
  have ha : Eval (atom (.set 3 false)) 1 d a := .base (.atom _ _)
  have hb : Eval (atom (.push 2 3)) 1 a b := .base (.atom _ _)
  have h0 : b.stacks 0 = d.stacks 0 := by
    simp [b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  have h1 : b.stacks 1 = d.stacks 1 := by
    simp [b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  have h2 : b.stacks 2 = [false] := by
    simp [b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hc]
  obtain ⟨n,next,he,hn,hn0,hn1,hn2⟩ :=
    countRecords_eval records suffix b (h0.trans hs) (h1.trans hp)
  refine ⟨1+(1+n),next,ha.seq (hb.seq he),by omega,hn0,hn1,?_⟩
  simpa [radixWord,h2] using hn2

#print axioms countRadix_eval


#print axioms readNext_eval
#print axioms skipLoop_eval
#print axioms command_eval
end GIR.Complexity.ProducerIndexedRecord
