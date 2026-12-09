import GIR.Complexity.Machine.ProducerArchiveCopy

/-! Runtime construction of the entire advice radix archive from one
length word per prepared block and the unary count of keys. The input
block-length archive is in reverse block order; each generated segment
is prepended. No advice vector or Cartesian product is preloaded. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram

/-- Six physical stacks: count, radix scratch, output, reversed block
lengths, key count, and copy temporary. -/
def archivePorts : Ports 4 6 := ⟨0,1,2,3,0,1,2⟩
theorem archivePorts_valid : Valid archivePorts := by constructor <;> decide

private theorem arAtom (a : StructuredProgram.Atom 4 6) (d : State 4 6) :
    Eval (atom a) 1 d (a.eval d) := .base (.atom _ _)
private theorem arSkip (d : State 4 6) : Eval (.base .skip) 0 d d := .base (.skip _)

/-- Build the radix length+1 directly, consuming one length-delimited
record. The extra initial true mark accounts for the zero choice. -/
def readBlock : Cmd 4 6 := seqs [atom (.set 0 false), atom (.push 1 0),
  atom (.set 0 true), atom (.push 1 0), atom (.pop 3 0 1), drain archivePorts 3 1]

set_option maxHeartbeats 1000000 in
theorem readBlock_eval (m : Nat) (suffix : List Bool) (d : State 4 6)
    (hs : d.stacks 3 = radixWord m ++ suffix) (hb : d.stacks 1 = []) :
    ∃ next, Eval readBlock (3*m+6) d next ∧ next.stacks 3 = suffix ∧
      next.stacks 1 = radixWord (m+1) ∧
      (∀ i, i ≠ 3 → i ≠ 1 → next.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → next.regs i = d.regs i) := by
  let d1 := (StructuredProgram.Atom.set 0 false).eval d
  let d2 := (StructuredProgram.Atom.push 1 0).eval d1
  let d3 := (StructuredProgram.Atom.set 0 true).eval d2
  let d4 := (StructuredProgram.Atom.push 1 0).eval d3
  let d5 := (StructuredProgram.Atom.pop 3 0 1).eval d4
  have hv : d5.regs archivePorts.value = decide (0 < m) := by
    cases m <;> simp (config := {zetaDelta := true}) [archivePorts,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,hs,hb]
  have hp : d5.regs archivePorts.present = true := by
    cases m <;> simp (config := {zetaDelta := true}) [archivePorts,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,hs,hb]
  have hs' : d5.stacks 3 = (radixWord m).tail ++ suffix := by
    cases m <;> simp (config := {zetaDelta := true}) [archivePorts,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,radixWord,List.replicate_succ,Function.update_same,Function.update_noteq,hs,hb]
  have hb' : d5.stacks 1 = [true,false] := by
    simp (config := {zetaDelta := true}) [archivePorts,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,hs,hb]
  obtain ⟨next,he,_,_,hsrc,hdst,hframe⟩ := drain_eval archivePorts (by decide) 3 1 (by decide) m suffix [true,false] d5 hv hp hs' hb'
  have h := Eval.seq (arAtom (.set 0 false) d) (Eval.seq (arAtom (.push 1 0) d1)
    (Eval.seq (arAtom (.set 0 true) d2) (Eval.seq (arAtom (.push 1 0) d3)
      (Eval.seq (arAtom (.pop 3 0 1) d4) (Eval.seq he (arSkip next))))))
  have hc : 1+(1+(1+(1+(1+((3*m+1)+0))))) = 3*m+6 := by omega
  rw [hc] at h
  refine ⟨next,h,hsrc,?_,?_,?_⟩
  · rw [hdst]; simp [radixWord,List.replicate_succ',List.append_assoc]
  · intro i h3 h1
    rw [hframe.2 i h3 h1]
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,h3,h1]
  · intro i h0 h1
    rw [hframe.1 i h0 h1]
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,BitProgram.execInstr,BitProgram.readRegs,Function.update_same,Function.update_noteq,h0,h1]

def clearRadix : Cmd 4 6 := .call (StackRoutines.clearProgram 1 0 1)

def clearedRadix (d : State 4 6) : State 4 6 :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks 1 d.stacks⟩

theorem clearRadix_eval (d : State 4 6) :
    Eval clearRadix (2*(d.stacks 1).length+3) d (clearedRadix d) :=
  .call _ (ListRegisterProgram.clear_run 1 0 1 d.regs d.stacks)

structure ArchiveReady (ms : List Nat) (k : Nat) (out : List Bool) (d : State 4 6) : Prop where
  counter : d.stacks 0 = []
  radix : d.stacks 1 = []
  output : d.stacks 2 = out
  blocks : d.stacks 3 = radixWords ms
  keys : d.stacks 4 = List.replicate k true
  temp : d.stacks 5 = []

def ArchiveRegs (a b : State 4 6) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 1 → b.regs i = a.regs i

theorem ArchiveRegs.trans {a b c : State 4 6} (h : ArchiveRegs a b) (h' : ArchiveRegs b c) :
    ArchiveRegs a c := fun i hi hj => (h' i hi hj).trans (h i hi hj)

def peekBlock : Cmd 4 6 := atom (.peek 3 0 1)

theorem peekBlock_eval (ms : List Nat) (k : Nat) (out : List Bool) (d : State 4 6)
    (h : ArchiveReady ms k out d) :
    ∃ next, Eval peekBlock 1 d next ∧ ArchiveReady ms k out next ∧
      next.regs 1 = !ms.isEmpty ∧ ArchiveRegs d next := by
  let next := (StructuredProgram.Atom.peek 3 0 1).eval d
  refine ⟨next,arAtom _ _,?_,?_,?_⟩
  · rcases h with ⟨hc,hr,ho,hb,hk,ht⟩
    constructor <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hc,hr,ho,hb,hk,ht]
  · have hb := h.blocks
    cases ms with
    | nil => simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,radixWords,hb]
    | cons m ms => cases m <;> simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,radixWords,radixWord,List.replicate_succ,hb]
  · intro i h0 h1
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,Function.update_same,Function.update_noteq,h0,h1]

def archiveBlock : Cmd 4 6 := seqs [readBlock,copyWord archivePorts 4 0 5,
  repeatWord archivePorts 5,clearRadix,peekBlock]

def blockSteps (m k : Nat) : Nat :=
  (3*m+6)+(7*k+5)+(k*(7*(m+1+1)+7)+2)+(2*(m+1+1)+3)+1

set_option maxHeartbeats 1000000 in
theorem archiveBlock_eval (m k : Nat) (ms : List Nat) (out : List Bool) (d : State 4 6)
    (h : ArchiveReady (m::ms) k out d) :
    ∃ t next, t ≤ blockSteps m k ∧ Eval archiveBlock t d next ∧
      ArchiveReady ms k (radixWords (List.replicate k (m+1)) ++ out) next ∧
      next.regs 1 = !ms.isEmpty ∧ ArchiveRegs d next := by
  obtain ⟨a,hr,hs,hw,hframe,hreg⟩ := readBlock_eval m (radixWords ms) d h.blocks h.radix
  have hkeys : a.stacks 4 = List.replicate k true := (hframe 4 (by decide) (by decide)).trans h.keys
  have hcount : a.stacks 0 = [] := (hframe 0 (by decide) (by decide)).trans h.counter
  have htmp : a.stacks 5 = [] := (hframe 5 (by decide) (by decide)).trans h.temp
  have hout : a.stacks 2 = out := (hframe 2 (by decide) (by decide)).trans h.output
  let b := copyWordResult archivePorts 4 0 a
  have hc := copyWord_eval archivePorts 4 0 5 (by decide) (by decide) (by decide) (by decide) a htmp
  rw [hkeys,List.length_replicate] at hc
  have hbc : b.stacks 0 = List.replicate k true := by
    change (copyWordResult archivePorts 4 0 a).stacks 0 = _
    rw [copyWord_output,hkeys,hcount,List.append_nil]
  have hbw : b.stacks 1 = radixWord (m+1) := (copyWord_stack_frame archivePorts 4 0 1 a (by decide)).trans hw
  have hbo : b.stacks 2 = out := (copyWord_stack_frame archivePorts 4 0 2 a (by decide)).trans hout
  have hbt : b.stacks 5 = [] := (copyWord_stack_frame archivePorts 4 0 5 a (by decide)).trans htmp
  obtain ⟨u,c,hu,he,hcc,hrep⟩ := repeatRadix_eval archivePorts archivePorts_valid 5
    (by decide) (by decide) (by decide) (m+1) k out b hbc hbw hbo hbt
  rcases hrep with ⟨hcw,hco,hct,hcf,hcr⟩
  let e := clearedRadix c
  have hclear := clearRadix_eval c
  change c.stacks 1 = radixWord (m+1) at hcw
  rw [hcw] at hclear
  have hlen : (radixWord (m+1)).length = m+1+1 := by simp [radixWord]
  rw [hlen] at hclear
  have ef : ∀ i, i ≠ 1 → e.stacks i = c.stacks i := by
    intro i hi
    exact StackRoutines.clearStacks_frame 1 i c.stacks hi
  have hready : ArchiveReady ms k (radixWords (List.replicate k (m+1)) ++ out) e := by
    constructor
    · exact (ef 0 (by decide)).trans hcc
    · exact StackRoutines.clearStacks_src 1 c.stacks
    · exact (ef 2 (by decide)).trans hco
    · exact (ef 3 (by decide)).trans ((hcf 3 (by decide) (by decide)).trans
        ((copyWord_stack_frame archivePorts 4 0 3 a (by decide)).trans hs))
    · exact (ef 4 (by decide)).trans ((hcf 4 (by decide) (by decide)).trans
        ((copyWord_stack_frame archivePorts 4 0 4 a (by decide)).trans hkeys))
    · exact (ef 5 (by decide)).trans hct
  obtain ⟨next,hpeek,hnext,hflag,hf⟩ := peekBlock_eval ms k _ e hready
  have htrace := Eval.seq hr (Eval.seq hc (Eval.seq he (Eval.seq hclear (Eval.seq hpeek (arSkip next)))))
  refine ⟨_,next,?_,htrace,hnext,hflag,?_⟩
  · unfold blockSteps
    omega
  · intro i h0 h1
    exact (hf i h0 h1).trans ((StackRoutines.readRegs_frame c.regs 0 1 i none h0 h1).trans
      ((hcr i h0 h1).trans ((copyWord_register_frame archivePorts 4 0 a i h0 h1).trans (hreg i h0 h1))))

def expandedRadices (ms : List Nat) (k : Nat) : List Nat :=
  ms.flatMap (fun m => List.replicate k (m+1))

def archiveLoop : Cmd 4 6 := .while 1 archiveBlock

def archiveLoopSteps (ms : List Nat) (k : Nat) : Nat :=
  (ms.map (fun m => blockSteps m k+1)).sum+1

theorem archiveLoop_eval (ms : List Nat) (k : Nat) (out : List Bool) (d : State 4 6)
    (h : ArchiveReady ms k out d) (hg : d.regs 1 = !ms.isEmpty) :
    ∃ t next, t ≤ archiveLoopSteps ms k ∧ Eval archiveLoop t d next ∧
      ArchiveReady [] k (radixWords (expandedRadices ms.reverse k) ++ out) next ∧
      ArchiveRegs d next := by
  let cursorStep : List Nat × List Bool → List Nat × List Bool := fun c =>
    match c.1 with
    | [] => c
    | m::ms => (ms,radixWords (List.replicate k (m+1)) ++ c.2)
  let running : List Nat × List Bool → Bool := fun c => !c.1.isEmpty
  let budget : Nat → (List Nat × List Bool) → Nat := fun _ c => archiveLoopSteps c.1 k
  let R : (List Nat × List Bool) → State 4 6 → Prop := fun c e =>
    ArchiveReady c.1 k c.2 e ∧ e.regs 1 = running c ∧ ArchiveRegs d e
  have advance : ∀ j c e, running c = true → R c e →
      ∃ t next, t + budget j (cursorStep c) + 1 ≤ budget (j+1) c ∧
        Eval archiveBlock t e next ∧ R (cursorStep c) next := by
    rintro j ⟨xs,o⟩ e hrun ⟨hready,_,hframe⟩
    cases xs with
    | nil => simp [running] at hrun
    | cons m xs =>
      obtain ⟨t,next,ht,he,hnext,hg',hf⟩ := archiveBlock_eval m k xs o e hready
      refine ⟨t,next,?_,he,?_⟩
      · simp only [budget,cursorStep,archiveLoopSteps,List.map_cons,List.sum_cons]
        omega
      · exact ⟨hnext,hg',hframe.trans hf⟩
  let final : List Nat × List Bool :=
    ([],radixWords (expandedRadices ms.reverse k) ++ out)
  have walk : ∀ (xs : List Nat) (o : List Bool),
      FiniteCursorWalk cursorStep running xs.length (xs,o)
        ([],radixWords (expandedRadices xs.reverse k) ++ o) := by
    intro xs
    induction xs with
    | nil =>
      intro o
      simpa [expandedRadices,radixWords] using
        (FiniteCursorWalk.nil (step := cursorStep) (running := running) ([],o))
    | cons m xs ih =>
      intro o
      apply FiniteCursorWalk.cons rfl
      change FiniteCursorWalk cursorStep running xs.length
        (xs,radixWords (List.replicate k (m+1)) ++ o)
        ([],radixWords (expandedRadices (m::xs).reverse k) ++ o)
      simpa [expandedRadices,List.reverse_cons,List.flatMap_append,radixWords,List.append_assoc] using
        ih (radixWords (List.replicate k (m+1)) ++ o)
  obtain ⟨t,next,ht,he,hfinal⟩ :=
    measuredWalkBudget cursorStep running 1 archiveBlock budget R
      (fun _ _ hr => hr.2.1) advance ms.length (ms,out) final d (walk ms out).inductFrom rfl
      (by simp [budget,final,archiveLoopSteps]) ⟨h,hg,fun _ _ _ => rfl⟩
  exact ⟨t,next,ht,he,hfinal.1,hfinal.2.2⟩

/-- Start with reversed block lengths and an unmodified unary key count.
Finish with the canonical ordered archive; the block input is consumed,
and all scratch stacks are cleared. -/
def adviceArchive : Cmd 4 6 := .seq peekBlock archiveLoop

theorem adviceArchive_eval (ms : List Nat) (k : Nat) (d : State 4 6)
    (h : ArchiveReady ms.reverse k [] d) :
    ∃ t next, t ≤ archiveLoopSteps ms.reverse k+1 ∧ Eval adviceArchive t d next ∧
      ArchiveReady [] k (radixWords (expandedRadices ms k)) next ∧ ArchiveRegs d next := by
  obtain ⟨a,hp,ha,hg,hr⟩ := peekBlock_eval ms.reverse k [] d h
  obtain ⟨t,next,ht,he,hn,hf⟩ := archiveLoop_eval ms.reverse k [] a ha hg
  refine ⟨1+t,next,by omega,.seq hp he,?_,hr.trans hf⟩
  simpa using hn

#print axioms readBlock_eval
#print axioms archiveBlock_eval
#print axioms archiveLoop_eval
#print axioms adviceArchive_eval

/-- The physical scan's output uses precisely the source's block/key order. -/
theorem expandedRadices_blocks (bs : List (List α)) (ks : List γ) :
    expandedRadices (bs.map List.length) ks.length =
      bs.flatMap (fun b => ks.map (fun _ => b.length+1)) := by
  have hc (x : Nat) : List.replicate ks.length x = ks.map (fun _ => x) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change x :: List.replicate ks.length x = x :: ks.map (fun _ => x)
      exact congrArg (List.cons x) ih
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,expandedRadices,List.flatMap_cons] at ih ⊢
    rw [hc,ih]

theorem expandedRadices_prepared (p : GIR.Geography.Prepared) :
    expandedRadices (p.blocks.map List.length) p.keys.length = adviceRadices p :=
  expandedRadices_blocks p.blocks p.keys

theorem blockSteps_le (m k : Nat) : blockSteps m k+1 ≤ 50*(k+1)*(m+1) := by
  simp only [blockSteps,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  rw [show k*(7*m) = 7*(k*m) by ac_rfl]
  omega

theorem archiveLoopSteps_le (ms : List Nat) (k : Nat) :
    archiveLoopSteps ms k ≤ 50*(k+1)*(ms.sum+ms.length)+1 := by
  induction ms with
  | nil => simp [archiveLoopSteps]
  | cons m ms ih =>
    have hm := blockSteps_le m k
    simp only [archiveLoopSteps,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    simp only [Nat.mul_add] at hm ih ⊢
    omega

/-- Prepared block lengths and key count are the only data supplied to
this physical archive constructor. Their own production is separate. -/
theorem prepared_adviceArchive_eval (p : GIR.Geography.Prepared) (d : State 4 6)
    (h : ArchiveReady (p.blocks.map List.length).reverse p.keys.length [] d) :
    ∃ t next, t ≤ 50*(p.keys.length+1)*((p.blocks.map List.length).sum+p.blocks.length)+2 ∧
      Eval adviceArchive t d next ∧
      ArchiveReady [] p.keys.length (radixWords (adviceRadices p)) next ∧ ArchiveRegs d next := by
  obtain ⟨t,next,ht,he,hn,hf⟩ := adviceArchive_eval (p.blocks.map List.length) p.keys.length d h
  have hcost := archiveLoopSteps_le (p.blocks.map List.length).reverse p.keys.length
  simp only [List.sum_reverse,List.length_reverse,List.length_map] at hcost
  rw [expandedRadices_prepared] at hn
  exact ⟨t,next,by omega,he,hn,hf⟩

#print axioms expandedRadices_prepared
#print axioms archiveLoopSteps_le
#print axioms prepared_adviceArchive_eval
end GIR.Complexity.ProducerControl
