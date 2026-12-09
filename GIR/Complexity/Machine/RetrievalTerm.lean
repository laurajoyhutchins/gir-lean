import GIR.Complexity.Machine.SignedRetrieval
import GIR.Complexity.Machine.CanonicalTermFrame

/-! Actual retrieval-to-term routing. The coefficient workspace is
embedded in a larger fixed machine. Stack 21 is the real framed key;
the sign bit is read from the retrieval's output port 16 and the
magnitude stays on shared port 0. No host serialization occurs between
the two calls. The coordinate key itself is an input boundary. -/
namespace GIR.Complexity.RetrievalTerm
open GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BinaryArithmetic

abbrev Data := StructuredProgram.State 16 22
abbrev Code := Cmd 16 22

def retrieveRegs : Fin 12 → Fin 16 := Fin.castAdd 4
def retrieveStacks : Fin 18 → Fin 22 := Fin.castAdd 4
theorem retrieveRegs_inj : Function.Injective retrieveRegs := Fin.castAdd_injective 12 4
theorem retrieveStacks_inj : Function.Injective retrieveStacks := Fin.castAdd_injective 18 4

def termRegs : Fin 4 → Fin 16 := ![12,13,14,15]
def termStacks : Fin 5 → Fin 22 := ![0,18,19,20,21]
theorem termRegs_inj : Function.Injective termRegs := by decide
theorem termStacks_inj : Function.Injective termStacks := by decide

def retrieveView (d : Data) := projectState retrieveRegs retrieveStacks d
def termView (d : Data) := projectState termRegs termStacks d

def retrieve : Code := liftCommand SignedRetrieval.command 5 0 retrieveRegs retrieveStacks
def readSign : Code := .base (.atom (.pop 16 15 8))
def frame : Code := liftCommand CanonicalTermFrame.command 0 4 termRegs termStacks
def command : Code := .seq retrieve (.seq readSign frame)

noncomputable def initial (rs : Fin 8 → Bool) (s t : Mask) (d : Nat) (key : List Bool) : Data :=
  embedState retrieveRegs retrieveStacks
    ⟨fun _ => false,Function.update (fun _ => []) 21 key⟩
    (SignedRetrieval.initial rs s t d)

theorem retrieve_side (a : Data) (b : SignedRetrieval.Data) (i : Fin 22)
    (hi : 18 ≤ i.val) :
    (embedState retrieveRegs retrieveStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have hv : (retrieveStacks j).val < 18 := j.isLt
  rw [hj] at hv
  omega

theorem readSign_eval_presence (a : Data) :
    ∃ b, Eval readSign 1 a b ∧
      b.regs 15 = (a.stacks 16).headD false ∧
      b.regs 8 = (! (a.stacks 16).isEmpty) ∧
      (∀ i : Fin 22, i ≠ 16 → b.stacks i = a.stacks i) := by
  let b := (StructuredProgram.Atom.pop (16 : Fin 22) (15 : Fin 16) 8).eval a
  refine ⟨b,.base (.atom _ _),?_,?_,?_⟩
  · cases h : a.stacks 16 <;> simp [b,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,h]
  · cases h : a.stacks 16 <;> simp [b,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,h]
  · intro i hi
    cases h : a.stacks 16 <;> simp [b,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,hi,h]

theorem readSign_eval (a : Data) :
    ∃ b, Eval readSign 1 a b ∧
      b.regs 15 = (a.stacks 16).headD false ∧
      (∀ i : Fin 22, i ≠ 16 → b.stacks i = a.stacks i) := by
  obtain ⟨b,h,hs,_,hf⟩ := readSign_eval_presence a
  exact ⟨b,h,hs,hf⟩

/-- Exact canonical term for the actual retrieval coefficient and supplied
coordinate key, with the physical normalization and sign routing charged.
The bound is independent of the supplied cutoff and key length. -/
theorem command_eval_presence (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (e : Exponent) :
    ∃ u out, u ≤ 2700*(s.length+2)^3 ∧
      Eval command u (initial rs s t d (encodeRecords (e.map binaryNat))) out ∧
      out.stacks 21 = (termWords binaryNat (e,GIR.Linear.coefficient s t d)).payload ∧
      out.stacks 0 = [] ∧ out.stacks 18 = [] ∧ out.stacks 19 = [] ∧ out.stacks 20 = [] ∧
      out.regs 8 = decide (GIR.Linear.coefficient s t d ≠ 0) := by
  let a := initial rs s t d (encodeRecords (e.map binaryNat))
  let c := GIR.Linear.coefficient s t d
  obtain ⟨u,z,hu,hz,_,_,hm,hs,hw,hpresent⟩ := SignedRetrieval.command_eval_fields_sign rs s t d hl
  have hview : retrieveView a = SignedRetrieval.initial rs s t d :=
    projectState_embed retrieveRegs retrieveStacks _ _ retrieveRegs_inj retrieveStacks_inj
  rw [← hview] at hz
  let b := embedState retrieveRegs retrieveStacks a z
  have hb : Eval retrieve (u+1) a b :=
    eval_liftCommand_from_state SignedRetrieval.command 5 0 retrieveRegs retrieveStacks
      a retrieveRegs_inj retrieveStacks_inj hz
  have hb0 : b.stacks 0 = z.stacks 0 :=
    embedState_stack retrieveRegs retrieveStacks a z retrieveStacks_inj 0
  have hb16 : b.stacks 16 = z.stacks 16 :=
    embedState_stack retrieveRegs retrieveStacks a z retrieveStacks_inj 16
  have hb18 : b.stacks 18 = [] := by
    rw [retrieve_side a z 18 (by decide)]
    exact retrieve_side _ _ 18 (by decide)
  have hb19 : b.stacks 19 = [] := by
    rw [retrieve_side a z 19 (by decide)]
    exact retrieve_side _ _ 19 (by decide)
  have hb20 : b.stacks 20 = [] := by
    rw [retrieve_side a z 20 (by decide)]
    exact retrieve_side _ _ 20 (by decide)
  have hb21 : b.stacks 21 = encodeRecords (e.map binaryNat) := by
    rw [retrieve_side a z 21 (by decide)]
    exact (retrieve_side _ _ 21 (by decide)).trans (by simp)
  obtain ⟨q,hq,hqSign,hqPresent,hqFrame⟩ := readSign_eval_presence b
  let x := termView q
  have hx1 : x.stacks 1 = [] := (hqFrame 18 (by decide)).trans hb18
  have hx2 : x.stacks 2 = [] := (hqFrame 19 (by decide)).trans hb19
  have hx3 : x.stacks 3 = [] := (hqFrame 20 (by decide)).trans hb20
  have hx0 : x.stacks 0 = z.stacks 0 := (hqFrame 0 (by decide)).trans hb0
  have hxSign : x.regs 3 = decide (c < 0) := by
    change q.regs 15 = _
    rw [hqSign,hb16]
    exact hs
  have hxKey : x.stacks 4 = encodeRecords (e.map binaryNat) :=
    (hqFrame 21 (by decide)).trans hb21
  obtain ⟨v,y,hy,hv,hpayload,hclear⟩ :=
    CanonicalTermFrame.command_eval x e c hx1 hx2 hx3
      (by rw [hx0]; exact hm) hxSign hxKey
  let out := embedState termRegs termStacks q y
  have hout : Eval frame (v+1) q out :=
    eval_liftCommand_from_state CanonicalTermFrame.command 0 4 termRegs termStacks
      q termRegs_inj termStacks_inj hy
  rw [hx0] at hv
  have hpow : s.length+2 ≤ (s.length+2)^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < s.length+2)
      (by decide : 1 ≤ 3)
  refine ⟨(u+1)+(1+(v+1)),out,by omega,hb.seq (hq.seq hout),?_,?_,?_,?_,?_,?_⟩
  · exact (embedState_stack termRegs termStacks q y termStacks_inj 4).trans hpayload
  · exact (embedState_stack termRegs termStacks q y termStacks_inj 0).trans (hclear 0 (by decide))
  · exact (embedState_stack termRegs termStacks q y termStacks_inj 1).trans (hclear 1 (by decide))
  · exact (embedState_stack termRegs termStacks q y termStacks_inj 2).trans (hclear 2 (by decide))
  · exact (embedState_stack termRegs termStacks q y termStacks_inj 3).trans (hclear 3 (by decide))

  · rw [show out.regs 8 = q.regs 8 from
      embedState_register_frame termRegs termStacks q y 8 (by decide), hqPresent,hb16]
    exact hpresent

theorem command_eval (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (e : Exponent) :
    ∃ u out, u ≤ 2700*(s.length+2)^3 ∧
      Eval command u (initial rs s t d (encodeRecords (e.map binaryNat))) out ∧
      out.stacks 21 = (termWords binaryNat (e,GIR.Linear.coefficient s t d)).payload ∧
      out.stacks 0 = [] ∧ out.stacks 18 = [] ∧ out.stacks 19 = [] ∧ out.stacks 20 = [] := by
  obtain ⟨u,out,hu,he,hp,h0,h18,h19,h20,_⟩ := command_eval_presence rs s t d hl e
  exact ⟨u,out,hu,he,hp,h0,h18,h19,h20⟩

#print axioms readSign_eval_presence
#print axioms command_eval_presence
#print axioms readSign_eval
#print axioms command_eval
end GIR.Complexity.RetrievalTerm
