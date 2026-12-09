import GIR.Complexity.Machine.RetrievalCutoff
import GIR.Complexity.Machine.RetrievalCutoffParity
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import Mathlib.Tactic.FinCases

/-! Signed retrieval coefficient on real mask/cutoff words. Parity uses
separate registers and scratch, retains the cutoff for the binomial
call, and is executed only after the cutoff comparison admits the
nonzero branch. Zero is represented by an empty sign port and an
empty magnitude; nonzero has a one-bit sign. Canonical magnitude
normalization and term framing are subsequent physical operations. -/
namespace GIR.Complexity.SignedRetrieval
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic
open GIR.RobustRetrieval

abbrev Data := StructuredProgram.State 12 18
abbrev Code := Cmd 12 18

def regs : Fin 8 → Fin 12 := Fin.castAdd 4
def stackMap : Fin 16 → Fin 18 := Fin.castAdd 2
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 8 4
theorem stacks_inj : Function.Injective stackMap := Fin.castAdd_injective 16 2

def parityRegs : Fin 4 → Fin 12 := ![8,9,10,11]
def parityStacks : Fin 3 → Fin 18 := ![15,17,16]
theorem parityRegs_inj : Function.Injective parityRegs := by decide
theorem parityStacks_inj : Function.Injective parityStacks := by decide

def view (d : Data) := projectState regs stackMap d
def lifted (c : Cmd 8 16) : Code := liftCommand c 5 0 regs stackMap
def parity : Code := .call (ProgramLinking.liftProgram RetrievalCutoffParity.program parityRegs parityStacks)
def scan : Code := lifted (.base RetrievalMaskDistance.scan)
def compare : Code := lifted RetrievalCutoff.compare
def nonzero : Code := .seq parity (lifted RetrievalCutoff.nonzero)
def command : Code := .seq scan (.seq compare (.ite 3 (.base .skip) nonzero))

noncomputable def initial (rs : Fin 8 → Bool) (s t : Mask) (d : Nat) : Data :=
  embedState regs stackMap ⟨fun _ => false,fun _ => []⟩
    (RetrievalMaskDistance.scanState rs s t 0 d)

theorem view_embed (frame : Data) (a : BinomialCountedLoop.Data) :
    view (embedState regs stackMap frame a) = a := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; exact embedState_register regs stackMap frame a regs_inj i
  · funext i; exact embedState_stack regs stackMap frame a stacks_inj i

theorem lift_eval (c : Cmd 8 16) (frame : Data) (t : Nat) (a : BinomialCountedLoop.Data)
    (h : Eval c t (view frame) a) :
    Eval (lifted c) (t+1) frame (embedState regs stackMap frame a) :=
  eval_liftCommand_from_state c 5 0 regs stackMap frame regs_inj stacks_inj h

theorem lift_side (frame : Data) (a : BinomialCountedLoop.Data) (i : Fin 18)
    (hi : 16 ≤ i.val) :
    (embedState regs stackMap frame a).stacks i = frame.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have hv : (stackMap j).val < 16 := j.isLt
  rw [hj] at hv
  omega

/-- Parity modifies only its disjoint registers and two spare stacks;
the shared cutoff word is restored by the actual parity program. -/
theorem parity_eval (frame : Data) (d : Nat)
    (hd : frame.stacks 15 = List.replicate d true)
    (h16 : frame.stacks 16 = []) (h17 : frame.stacks 17 = []) :
    ∃ out, Eval parity (8*d+8) frame out ∧ view out = view frame ∧
      out.stacks 16 = [decide (d%2=0)] ∧ out.stacks 17 = [] := by
  let rs := frame.regs ∘ parityRegs
  let a := RetrievalCutoffParity.data rs d 0
  obtain ⟨rf,he⟩ := RetrievalCutoffParity.program_eval rs d
  let b := RetrievalCutoffParity.result rf d (decide (d%2=0))
  let out := embedState parityRegs parityStacks frame b
  have ha : embedState parityRegs parityStacks frame a = frame := by
    apply embedState_eq_of_ports parityRegs parityStacks frame frame a parityRegs_inj parityStacks_inj
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> simp [a,RetrievalCutoffParity.data,parityStacks,hd,h16,h17]
    · intro i hi; rfl
  have h := eval_call_lifted RetrievalCutoffParity.program parityRegs parityStacks frame
    parityRegs_inj parityStacks_inj (a:=a) (b:=b) he
  rw [ha] at h
  refine ⟨out,h,?_,?_,?_⟩
  · apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change out.regs (regs i) = frame.regs (regs i)
      apply embedState_register_frame
      rintro ⟨j,hj⟩
      have h1 : 8 ≤ (parityRegs j).val := by fin_cases j <;> decide
      have h2 : (regs i).val < 8 := i.isLt
      rw [hj] at h1
      omega
    · funext i
      change out.stacks (stackMap i) = frame.stacks (stackMap i)
      by_cases hi : i = 15
      · subst i
        change out.stacks (parityStacks 0) = frame.stacks 15
        exact (embedState_stack parityRegs parityStacks frame b parityStacks_inj 0).trans hd.symm
      · apply embedState_stack_frame
        rintro ⟨j,hj⟩
        have hv := congrArg Fin.val hj
        fin_cases j <;> simp [parityStacks,stackMap] at hv
        · apply hi; exact Fin.ext hv.symm
        · omega
        · omega
  · exact embedState_stack parityRegs parityStacks frame b parityStacks_inj 2
  · exact embedState_stack parityRegs parityStacks frame b parityStacks_inj 1

def decoded (a : Data) : Int :=
  if (a.stacks 16).headD false then -(toNat (a.stacks 0) : Int)
  else (toNat (a.stacks 0) : Int)

/-- Both branches are executed by a fixed linked command. The parity
cost is bounded by the mask width, even for unbounded supplied d. -/
theorem command_eval_fields_sign (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) :
    ∃ u out, u ≤ 2600*(s.length+2)^3 ∧
      Eval command u (initial rs s t d) out ∧
      decoded out = GIR.Linear.coefficient s t d ∧ out.stacks 17 = [] ∧
      toNat (out.stacks 0) = (GIR.Linear.coefficient s t d).natAbs ∧
      (out.stacks 16).headD false = decide (GIR.Linear.coefficient s t d < 0) ∧
      (out.stacks 0).length ≤ s.length ∧
      (! (out.stacks 16).isEmpty) = decide (GIR.Linear.coefficient s t d ≠ 0) := by
  let a := initial rs s t d
  let r := miss s t
  obtain ⟨u,ra,hu,hs⟩ := RetrievalMaskDistance.scan_eval rs s t d hl
  have ha : view a = RetrievalMaskDistance.scanState rs s t 0 d :=
    view_embed _ _
  rw [← ha] at hs
  let b := embedState regs stackMap a (RetrievalMaskDistance.scanState ra [] [] r d)
  have hb := lift_eval (.base RetrievalMaskDistance.scan) a u _ (.base hs)
  obtain ⟨v,rb,hv,hc,hflag⟩ := RetrievalCutoff.compare_eval ra r d
  have hbv : view b = RetrievalMaskDistance.scanState ra [] [] r d := view_embed _ _
  rw [← hbv] at hc
  let c := embedState regs stackMap b
    (RetrievalMaskDistance.scanState rb [] [] r (if d < r then d else d-r))
  have hcv : view c = RetrievalMaskDistance.scanState rb [] [] r (if d < r then d else d-r) :=
    view_embed _ _
  have hce := lift_eval RetrievalCutoff.compare b v _ hc
  have hflag' : c.regs 3 = decide (r ≤ d) := by
    exact (embedState_register regs stackMap b _ regs_inj 3).trans hflag
  have h16 : c.stacks 16 = [] := by
    rw [lift_side b _ 16 (by decide),lift_side a _ 16 (by decide)]
    exact lift_side _ _ 16 (by decide)
  have h17 : c.stacks 17 = [] := by
    rw [lift_side b _ 17 (by decide),lift_side a _ 17 (by decide)]
    exact lift_side _ _ 17 (by decide)
  have hr : r ≤ s.length := GIR.Complexity.miss_le_width s t
  have habs := GIR.Linear.coefficient_abs s t d
  by_cases hd : d < r
  · have hcv' : view c = RetrievalMaskDistance.scanState rb [] [] r d := by
      simpa only [hd,ite_true] using hcv
    have hcut : c.stacks 15 = List.replicate d true := by
      exact congrArg (fun z : BinomialCountedLoop.Data => z.stacks 15) hcv'
    obtain ⟨e,he,hev,hsign,hclear⟩ := parity_eval c d hcut h16 h17
    have hpos : r = (r-1)+1 := by omega
    have hdrop := RetrievalMaskDistance.dropOne_eval rb (r-1) d
    rw [← hpos] at hdrop
    obtain ⟨w,out,hw,htrace,hcoef,_,_,hwidth⟩ :=
      BinomialInputPreparation.program_eval_width (readRegs rb 0 1 (some true)) (r-1) d (by omega)
    have hrun : Eval RetrievalCutoff.nonzero (1+w) (view e) out := by
      rw [hev,hcv']
      exact .seq (.base hdrop) (.call _ htrace)
    let z := embedState regs stackMap e out
    have hz := lift_eval RetrievalCutoff.nonzero e (1+w) out hrun
    have hf : c.regs 3 = false := by rw [hflag']; simp [show ¬ r ≤ d by omega]
    have hall : Eval command ((u+1)+((v+1)+(((8*d+8)+((1+w)+1))+1))) a z :=
      .seq hb (.seq hce (.ite_false hf (.seq he hz)))
    have hw' : w ≤ 2400*(s.length+2)^3 :=
      hw.trans ((BinomialInputPreparation.totalBound_cubic (r-1) d (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)))
    have hm : toNat (out.stacks 0) = (GIR.Linear.coefficient s t d).natAbs := by
      rw [hcoef,habs]
      simp [hl,show d < miss s t from hd,statsRun_correct,r]
    have hmword : z.stacks 0 = out.stacks 0 := embedState_stack regs stackMap e out stacks_inj 0
    have hsword : z.stacks 16 = [decide (d%2=0)] := (lift_side e out 16 (by decide)).trans hsign
    have hnonzero : GIR.Linear.coefficient s t d ≠ 0 :=
      (GIR.Linear.coefficient_nonzero_iff s t d).mpr ⟨hl,hd⟩
    have hneg : decide (d%2=0) = decide (GIR.Linear.coefficient s t d < 0) := by
      have hsign := GIR.Linear.coefficient_signed_magnitude s t d
      unfold GIR.Linear.tailSign at hsign
      by_cases h : d%2=0 <;> simp only [h,if_true,if_false] at hsign <;>
        simp [h,show (GIR.Linear.coefficient s t d < 0) ↔ d%2=0 by omega]
    refine ⟨_,z,?_,hall,?_,(lift_side e out 17 (by decide)).trans hclear,?_,?_,?_,?_⟩
    · have hpow : s.length+2 ≤ (s.length+2)^3 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < s.length+2) (by decide : 1 ≤ 3)
      omega
    · unfold decoded
      rw [lift_side e out 16 (by decide),hsign]
      change (if decide (d%2=0) then -(toNat (z.stacks 0) : Int)
        else (toNat (z.stacks 0) : Int)) = GIR.Linear.coefficient s t d
      rw [show z.stacks 0 = out.stacks 0 from embedState_stack regs stackMap e out stacks_inj 0,
        RetrievalCutoffParity.sign_decode]
      rw [hm]
      exact (GIR.Linear.coefficient_signed_magnitude s t d).symm
    · rw [hmword]; exact hm
    · rw [hsword]; exact hneg
    · rw [hmword]; omega
    · simp [hsword,hnonzero]
  · have hf : c.regs 3 = true := by rw [hflag']; simp [show r ≤ d by omega]
    have hall : Eval command ((u+1)+((v+1)+1)) a c :=
      .seq hb (.seq hce (.ite_true hf (.base (.skip _))))
    have hzero : c.stacks 0 = [] := by
      exact congrArg (fun z : BinomialCountedLoop.Data => z.stacks 0) hcv
    have hz : GIR.Linear.coefficient s t d = 0 := by
      by_contra hn
      exact hd ((GIR.Linear.coefficient_nonzero_iff s t d).mp hn).2
    refine ⟨_,c,?_,hall,?_,h17,?_,?_,?_,?_⟩
    · have hpow : s.length+2 ≤ (s.length+2)^3 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < s.length+2) (by decide : 1 ≤ 3)
      omega
    · simp [decoded,h16,hzero,hz]
    · simp [hzero,hz]
    · simp [h16,hz]
    · simp [hzero]
    · simp [h16,hz]

theorem command_eval_fields (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) :
    ∃ u out, u ≤ 2600*(s.length+2)^3 ∧
      Eval command u (initial rs s t d) out ∧
      decoded out = GIR.Linear.coefficient s t d ∧ out.stacks 17 = [] ∧
      toNat (out.stacks 0) = (GIR.Linear.coefficient s t d).natAbs ∧
      (out.stacks 16).headD false = decide (GIR.Linear.coefficient s t d < 0) ∧
      (out.stacks 0).length ≤ s.length := by
  obtain ⟨u,out,hu,he,hv,h17,hm,hs,hw,_⟩ := command_eval_fields_sign rs s t d hl
  exact ⟨u,out,hu,he,hv,h17,hm,hs,hw⟩

theorem command_eval (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) :
    ∃ u out, u ≤ 2600*(s.length+2)^3 ∧
      Eval command u (initial rs s t d) out ∧
      decoded out = GIR.Linear.coefficient s t d ∧ out.stacks 17 = [] := by
  obtain ⟨u,out,ht,he,hv,h17,_,_,_⟩ := command_eval_fields rs s t d hl
  exact ⟨u,out,ht,he,hv,h17⟩

#print axioms command_eval_fields_sign
#print axioms command_eval_fields
#print axioms parity_eval
#print axioms command_eval
end GIR.Complexity.SignedRetrieval
