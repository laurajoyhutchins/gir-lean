import GIR.Complexity.Machine.ProducerLocalCheckSpec
import OAI.Algorithms.SubexponentialSAT.ExecCNFMembership

/-! A physical two-sided check for one block/key. The dense assignment
is immutable. The left and right occurrence archives are consumed.
The right tally starts from a physical copy of gamma; equality with eta
therefore checks gamma+rightCount without a host arithmetic operation.
Both side flags are tested, and rejection is sticky across keys. -/
namespace GIR.Complexity.ProducerLocalCheckPair
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl (radixWord)

abbrev Data := State 13 11
abbrev Code := Cmd 13 11
def tallyRegs : Fin 9 → Fin 13 := Fin.castAdd 4
def leftStacks : Fin 7 → Fin 11 := ![0,2,3,4,5,6,7]
def rightStacks : Fin 7 → Fin 11 := ![1,2,3,4,5,6,8]
def eqRegs : Fin 7 → Fin 13 := Fin.castAdd 6
def leftEqStacks : Fin 5 → Fin 11 := ![0,7,9,4,5]
def rightEqStacks : Fin 5 → Fin 11 := ![1,8,10,4,5]
theorem tallyRegs_inj : Function.Injective tallyRegs := Fin.castAdd_injective 9 4
theorem eqRegs_inj : Function.Injective eqRegs := Fin.castAdd_injective 7 6
theorem leftStacks_inj : Function.Injective leftStacks := by decide
theorem rightStacks_inj : Function.Injective rightStacks := by decide
theorem leftEqStacks_inj : Function.Injective leftEqStacks := by decide
theorem rightEqStacks_inj : Function.Injective rightEqStacks := by decide

def tallyAt (st : Fin 7 → Fin 11) : Code :=
  liftCommand ProducerLocalCheckTally.command 0 6 tallyRegs st
def equalAt (st : Fin 5 → Fin 11) : Code :=
  liftCommand ExecCNFMembership.callback 1 4 eqRegs st
def copyPorts : ProducerControl.Ports 13 11 := ⟨0,1,2,3,4,5,6⟩
def seedRight : Code := ProducerControl.copyWord copyPorts 9 8 6
def atom (a : StructuredProgram.Atom 13 11) : Code := .base (.atom a)
def accumulate (active : Fin 13) : Code :=
  .seq (atom (.bnot 12 active))
    (.seq (atom (.bor 12 12 4)) (atom (.band 11 11 12)))

def command : Code := .seq seedRight
  (.seq (tallyAt leftStacks) (.seq (tallyAt rightStacks)
    (.seq (equalAt leftEqStacks) (.seq (accumulate 9)
      (.seq (equalAt rightEqStacks) (accumulate 10))))))

def tallyCost (xs : List Bool) (ids : List Nat) : Nat :=
  4+RecordPrograms.budget (ProducerLocalCheckTally.callbackCost xs) (ids.map radixWord)

/-- Reusable measured occurrence tally on a statically assigned frame. -/
theorem tallyAt_eval (st : Fin 7 → Fin 11) (hi : Function.Injective st)
    (xs : List Bool) (ids : List Nat) (d : Data)
    (valid : ∀ j ∈ ids, j < xs.length)
    (hs : d.stacks (st 0) = encodeRecords (ids.map radixWord))
    (hp : d.stacks (st 1) = [])
    (hinv : ProducerLocalCheckTally.Invariant xs (projectState tallyRegs st d)) :
    ∃ t e, Eval (tallyAt st) t d e ∧ t ≤ tallyCost xs ids ∧
      e.stacks (st 0) = [] ∧ e.stacks (st 1) = [] ∧
      ProducerLocalCheckTally.Invariant xs (projectState tallyRegs st e) ∧
      e.stacks (st 6) = List.replicate (ids.countP fun j => xs[j]!) true ++ d.stacks (st 6) ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, tallyRegs j ≠ i) → e.regs i = d.regs i) := by
  obtain ⟨u,b,he,hu,h0,h1,hI,h6⟩ := ProducerLocalCheckTally.command_eval xs ids []
    (projectState tallyRegs st d) valid (by simpa using hs) hp hinv
  let e := embedState tallyRegs st d b
  refine ⟨u+1,e,eval_liftCommand_from_state ProducerLocalCheckTally.command 0 6 tallyRegs st d
    tallyRegs_inj hi he,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold tallyCost; omega
  · exact (embedState_stack tallyRegs st d b hi 0).trans h0
  · exact (embedState_stack tallyRegs st d b hi 1).trans h1
  · rw [show projectState tallyRegs st e = b from projectState_embed tallyRegs st d b tallyRegs_inj hi]
    exact hI
  · exact (embedState_stack tallyRegs st d b hi 6).trans h6
  · intro i hh
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hh j hj
  · intro i hh
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hh j hj

/-- Exact equality test on unary counts, with no numeric interpretation
oracle: the already qualified word-equality code reads both words. -/
theorem equalAt_eval (st : Fin 5 → Fin 11) (hi : Function.Injective st)
    (a b : Nat) (d : Data)
    (ha : d.stacks (st 1) = List.replicate a true)
    (hb : d.stacks (st 2) = List.replicate b true)
    (h3 : d.stacks (st 3) = []) (h4 : d.stacks (st 4) = []) :
    ∃ t e, Eval (equalAt st) t d e ∧ t ≤ 20*(a+b+1)+1 ∧
      e.regs 4 = decide (a=b) ∧
      e.stacks (st 0) = d.stacks (st 0) ∧ e.stacks (st 1) = [] ∧
      e.stacks (st 2) = List.replicate b true ∧ e.stacks (st 3) = [] ∧ e.stacks (st 4) = [] ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, eqRegs j ≠ i) → e.regs i = d.regs i) := by
  let v := projectState eqRegs st d
  obtain ⟨u,hu,q,he,hq,q0,q1,q2,q3,q4,_,_⟩ := ExecCNFMembership.callback_eval v h3 h4
  have ha' : v.stacks 1 = List.replicate a true := ha
  have hb' : v.stacks 2 = List.replicate b true := hb
  simp only [ha',hb',List.length_replicate] at hu
  let e := embedState eqRegs st d q
  have hreg : e.regs 4 = q.regs 4 := embedState_register eqRegs st d q eqRegs_inj 4
  have hbool : decide (List.replicate a true = List.replicate b true) = decide (a=b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      simpa only [List.length_replicate] using congrArg List.length h
    · intro h; rw [h]
  rw [ha',hb',hbool] at hq
  refine ⟨u+1,e,eval_liftCommand_from_state ExecCNFMembership.callback 1 4 eqRegs st d
    eqRegs_inj hi he,by omega,hreg.trans hq,
    (embedState_stack eqRegs st d q hi 0).trans q0,
    (embedState_stack eqRegs st d q hi 1).trans q1,
    (embedState_stack eqRegs st d q hi 2).trans (q2.trans hb'),
    (embedState_stack eqRegs st d q hi 3).trans q3,
    (embedState_stack eqRegs st d q hi 4).trans q4,?_,?_⟩
  · intro i hh
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hh j hj
  · intro i hh
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hh j hj

theorem accumulate_eval (active : Fin 13) (hactive : active ≠ 12)
    (d : Data) :
    ∃ e, Eval (accumulate active) 3 d e ∧
      e.regs 11 = (d.regs 11 && (!d.regs active || d.regs 4)) ∧
      e.stacks = d.stacks ∧
      (∀ i, i ≠ 11 → i ≠ 12 → e.regs i = d.regs i) := by
  let a := (StructuredProgram.Atom.bnot (s:=11) (12 : Fin 13) active).eval d
  let b := (StructuredProgram.Atom.bor (s:=11) (12 : Fin 13) 12 4).eval a
  let e := (StructuredProgram.Atom.band (s:=11) (11 : Fin 13) 11 12).eval b
  refine ⟨e,.seq (.base (.atom _ _)) (.seq (.base (.atom _ _)) (.base (.atom _ _))),?_,rfl,?_⟩
  · simp [e,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,Function.update_same,Function.update_noteq]
  · intro i h11 h12
    simp [e,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h11,h12]

structure Ready (xs : List Bool) (li ri : List Nat) (eta gamma : Nat) (d : Data) : Prop where
  left : d.stacks 0 = encodeRecords (li.map radixWord)
  right : d.stacks 1 = encodeRecords (ri.map radixWord)
  payload : d.stacks 2 = []
  assignment : d.stacks 3 = xs
  work : d.stacks 4 = []
  index : d.stacks 5 = []
  scratch : d.stacks 6 = []
  leftTally : d.stacks 7 = []
  rightTally : d.stacks 8 = []
  gamma : d.stacks 9 = List.replicate gamma true
  eta : d.stacks 10 = List.replicate eta true

def count (xs : List Bool) (ids : List Nat) : Nat := ids.countP fun j => xs[j]!
def passed (xs : List Bool) (li ri : List Nat) (eta gamma : Nat) (left right : Bool) : Bool :=
  (!left || decide (count xs li=gamma)) &&
  (!right || decide (gamma+count xs ri=eta))

def allowance (xs : List Bool) (li ri : List Nat) (eta gamma : Nat) : Nat :=
  7*gamma+5+tallyCost xs li+tallyCost xs ri+
    20*(count xs li+gamma+1)+1+
    20*(gamma+count xs ri+eta+1)+1+6

set_option maxHeartbeats 2000000 in
/-- Physical two-sided per-key check including the charged copy of
gamma, both traversals, both comparisons and sticky acceptance. -/
theorem command_eval (xs : List Bool) (li ri : List Nat) (eta gamma : Nat) (d : Data)
    (hl : ∀ j ∈ li, j < xs.length) (hr : ∀ j ∈ ri, j < xs.length)
    (h : Ready xs li ri eta gamma d) :
    ∃ t e, Eval command t d e ∧ t ≤ allowance xs li ri eta gamma ∧
      e.regs 11 = (d.regs 11 && passed xs li ri eta gamma (d.regs 9) (d.regs 10)) ∧
      e.regs 9 = d.regs 9 ∧ e.regs 10 = d.regs 10 ∧
      e.stacks 3 = xs ∧ e.stacks 9 = List.replicate gamma true ∧
      e.stacks 10 = List.replicate eta true ∧
      (∀ i : Fin 11, i.val < 9 → i ≠ 3 → e.stacks i = []) := by
  let a := ProducerControl.copyWordResult copyPorts 9 8 d
  have ha := ProducerControl.copyWord_eval copyPorts 9 8 6
    (by decide) (by decide) (by decide) (by decide) d h.scratch
  have af (i : Fin 11) (hi : i ≠ 8) : a.stacks i = d.stacks i :=
    ProducerControl.copyWord_stack_frame copyPorts 9 8 i d hi
  have ar (i : Fin 13) (h0 : i ≠ 0) (h1 : i ≠ 1) : a.regs i = d.regs i :=
    ProducerControl.copyWord_register_frame copyPorts 9 8 d i h0 h1
  have a8 : a.stacks 8 = List.replicate gamma true := by
    change (ProducerControl.copyWordResult copyPorts 9 8 d).stacks 8 = _
    rw [ProducerControl.copyWord_output,h.gamma,h.rightTally,List.append_nil]
  have ai : ProducerLocalCheckTally.Invariant xs (projectState tallyRegs leftStacks a) :=
    ⟨(af 3 (by decide)).trans h.assignment,(af 4 (by decide)).trans h.work,
      (af 5 (by decide)).trans h.index,(af 6 (by decide)).trans h.scratch⟩
  obtain ⟨u,b,he,hu,b0,b2,bi,b7,bf,br⟩ := tallyAt_eval leftStacks leftStacks_inj xs li a hl
    ((af 0 (by decide)).trans h.left) ((af 2 (by decide)).trans h.payload) ai
  have b7' : b.stacks 7 = List.replicate (count xs li) true := by
    simpa [count,af 7 (by decide),h.leftTally] using b7
  have bi' : ProducerLocalCheckTally.Invariant xs (projectState tallyRegs rightStacks b) :=
    ⟨bi.1,bi.2.1,bi.2.2.1,bi.2.2.2⟩
  obtain ⟨v,c,hc,hv,c1,c2,ci,c8,cf,cr⟩ := tallyAt_eval rightStacks rightStacks_inj xs ri b hr
    ((bf 1 (by decide)).trans ((af 1 (by decide)).trans h.right)) b2 bi'
  have c8' : c.stacks 8 = List.replicate (gamma+count xs ri) true := by
    have hh : b.stacks 8 = List.replicate gamma true := (bf 8 (by decide)).trans a8
    rw [hh,← List.replicate_add] at c8
    simpa [count,Nat.add_comm] using c8
  have c7 : c.stacks 7 = List.replicate (count xs li) true := (cf 7 (by decide)).trans b7'
  have c9 : c.stacks 9 = List.replicate gamma true :=
    (cf 9 (by decide)).trans ((bf 9 (by decide)).trans ((af 9 (by decide)).trans h.gamma))
  have c10 : c.stacks 10 = List.replicate eta true :=
    (cf 10 (by decide)).trans ((bf 10 (by decide)).trans ((af 10 (by decide)).trans h.eta))
  have cR (i : Fin 13) (hi : 9 ≤ i.val) : c.regs i = d.regs i := by
    have hn : ∀ j, tallyRegs j ≠ i := by
      intro j hj
      have h := j.isLt
      have hh := congrArg Fin.val hj
      change j.val = i.val at hh
      omega
    exact (cr i hn).trans ((br i hn).trans (ar i
      (by intro he; subst i; simp at hi) (by intro he; subst i; simp at hi)))
  obtain ⟨w,m,hm,hw,mEq,m0,m7,m9,m4,m5,mf,mr⟩ :=
    equalAt_eval leftEqStacks leftEqStacks_inj (count xs li) gamma c c7 c9 ci.2.1 ci.2.2.1
  obtain ⟨n,hn,nFlag,nStacks,nRegs⟩ := accumulate_eval 9 (by decide) m
  have n8 : n.stacks 8 = List.replicate (gamma+count xs ri) true := by
    rw [nStacks,mf 8 (by decide),c8']
  have n10 : n.stacks 10 = List.replicate eta true := by
    rw [nStacks,mf 10 (by decide),c10]
  obtain ⟨z,k,hk,hz,kEq,k1,k8,k10,k4,k5,kf,kr⟩ :=
    equalAt_eval rightEqStacks rightEqStacks_inj (gamma+count xs ri) eta n n8 n10
      (by rw [nStacks]; exact m4) (by rw [nStacks]; exact m5)
  obtain ⟨e,hend,eFlag,eStacks,eRegs⟩ := accumulate_eval 10 (by decide) k
  have hflag9 : m.regs 9 = d.regs 9 := (mr 9 (by decide)).trans (cR 9 (by decide))
  have hflag10 : k.regs 10 = d.regs 10 :=
    (kr 10 (by decide)).trans ((nRegs 10 (by decide) (by decide)).trans
      ((mr 10 (by decide)).trans (cR 10 (by decide))))
  have hflag11 : k.regs 11 = n.regs 11 := kr 11 (by decide)
  have hacc : m.regs 11 = d.regs 11 := (mr 11 (by decide)).trans (cR 11 (by decide))
  have htrace := ha.seq (he.seq (hc.seq (hm.seq (hn.seq (hk.seq hend)))))
  refine ⟨_,e,htrace,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold allowance
    simp only [h.gamma,List.length_replicate]
    omega
  · rw [eFlag,hflag11,nFlag,hacc,hflag9,mEq,hflag10,kEq]
    simp only [passed,Bool.and_assoc]
  · exact (eRegs 9 (by decide) (by decide)).trans ((kr 9 (by decide)).trans
      ((nRegs 9 (by decide) (by decide)).trans hflag9))
  · exact (eRegs 10 (by decide) (by decide)).trans hflag10
  · rw [eStacks,kf 3 (by decide),nStacks,mf 3 (by decide)]
    exact ci.1
  · rw [eStacks,kf 9 (by decide),nStacks]
    exact m9
  · rw [eStacks,k10]
  · intro i hi hne
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      fin_cases i <;> simp_all
    rw [eStacks]
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [kf 0 (by decide),nStacks,m0,cf 0 (by decide),b0]
    · rw [k1,nStacks,mf 1 (by decide),c1]
    · rw [kf 2 (by decide),nStacks,mf 2 (by decide),c2]
    · exact k4
    · exact k5
    · rw [kf 6 (by decide),nStacks,mf 6 (by decide)]
      exact ci.2.2.2
    · rw [kf 7 (by decide),nStacks,m7]
    · exact k8

#print axioms tallyAt_eval
#print axioms equalAt_eval
#print axioms command_eval
end GIR.Complexity.ProducerLocalCheckPair
