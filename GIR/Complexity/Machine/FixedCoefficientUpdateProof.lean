import GIR.Complexity.Machine.FixedCoefficientUpdate
import Mathlib.Tactic.FinCases

/-! Measured refinement of the actual signed cell service. The arithmetic
word lemmas concern the recovered unsigned data routines; the Eval lemmas
concern the fixed linked commands, not host arithmetic. -/
namespace GIR.Complexity.FixedCoefficientUpdate
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram
open BinaryArithmetic

theorem addCarry_width (c : Bool) (xs ys : List Bool) (hl : xs.length = ys.length)
    (hf : toNat xs + toNat ys + bitVal c < 2^xs.length) :
    (addCarry c xs ys).length = xs.length := by
  induction xs generalizing ys c with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hl.symm
    subst ys
    cases c <;> simp [addCarry,carryAdd,bitVal] at hf ⊢
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have h := fullAdder_correct a b c
      have hf' : toNat xs + toNat ys + bitVal (carryBit a b c) < 2^xs.length := by
        simp only [toNat_cons,List.length_cons,Nat.pow_succ] at hf
        omega
      simpa only [addCarry,List.length_cons,Nat.add_right_cancel_iff] using
        ih (carryBit a b c) ys (by simpa using hl) hf'

private theorem isZero_append (xs ys : List Bool) :
    CounterPrograms.isZero (xs++ys) =
      (CounterPrograms.isZero xs && CounterPrograms.isZero ys) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [CounterPrograms.isZero,ih,Bool.and_assoc]

theorem isZero_reverse (xs : List Bool) :
    CounterPrograms.isZero xs.reverse = CounterPrograms.isZero xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons,isZero_append,CounterPrograms.isZero,ih,Bool.and_comm]

/-- The unsigned subtractor already preserves the width. Its existing
borrow theorem identifies the ordinary difference on admitted operands. -/
theorem subtract_value (xs ys : List Bool) (hl : xs.length = ys.length)
    (h : toNat ys ≤ toNat xs) :
    toNat (ModularArithmetic.subCarry false xs ys).1 = toNat xs - toNat ys := by
  have hc := ModularArithmetic.subCarry_correct false xs ys hl
  have hb := ModularArithmetic.subCarry_borrow_iff xs ys hl
  have hz : (ModularArithmetic.subCarry false xs ys).2 = false := by
    cases he : (ModularArithmetic.subCarry false xs ys).2 with
    | false => rfl
    | true => have := hb.mp he; omega
  simp [hz] at hc
  omega

abbrev AData := StructuredProgram.State 11 6

def arithmeticInput (regs : Fin 11 → Bool) (old incoming : List Bool) : AData :=
  ⟨regs, ![old.reverse,incoming,[],[],[],[]]⟩

def arithmeticOperands (regs : Fin 11 → Bool) (xs ys : List Bool) : AData :=
  ⟨regs, ![[],ys,xs,[],[],[]]⟩

def arithmeticResult (regs : Fin 11 → Bool) (word : List Bool) : AData :=
  ⟨regs, ![word,[],[],[],[],[]]⟩

private theorem atom_eval (a : StructuredProgram.Atom 11 6) (d : AData) :
    Eval (arithmeticAtom a) 1 d (a.eval d) := .base (.atom _ _)

private theorem transfer_eval (src dst : Fin 6) (d : AData) (h : src ≠ dst) :
    Eval (transferAt src dst) (3*(d.stacks src).length+3) d
      ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks src dst d.stacks⟩ :=
  .call _ (ListRegisterProgram.transfer_run src dst 0 1 h (by decide) d.regs d.stacks)

/-- Reverse the stored cell once and remove both sign bits. The original
magnitudes remain forward, and register ten is the branch condition. -/
theorem unpack_eval (regs : Fin 11 → Bool) (sx sy : Bool) (xs ys : List Bool) :
    ∃ rf, Eval unpack (3*xs.length+9)
      (arithmeticInput regs (sx::xs) (sy::ys)) (arithmeticOperands rf xs ys) ∧
      rf 8 = sx ∧ rf 9 = sy ∧ rf 10 = (sx ^^ sy) := by
  let d := arithmeticInput regs (sx::xs) (sy::ys)
  let a : AData := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 0 2 d.stacks⟩
  let b := (StructuredProgram.Atom.pop 2 8 0 : StructuredProgram.Atom 11 6).eval a
  let c := (StructuredProgram.Atom.pop 1 9 0 : StructuredProgram.Atom 11 6).eval b
  let e := (StructuredProgram.Atom.bxor 10 8 9 : StructuredProgram.Atom 11 6).eval c
  have h := Eval.seq (transfer_eval 0 2 d (by decide))
    (Eval.seq (atom_eval (.pop 2 8 0) a)
      (Eval.seq (atom_eval (.pop 1 9 0) b) (atom_eval (.bxor 10 8 9) c)))
  have he : e = arithmeticOperands e.regs xs ys := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [e,c,b,a,d,arithmeticInput,arithmeticOperands,
      StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,StackRoutines.transferStacks]
  have hl : (d.stacks 0).length = xs.length+1 := by simp [d,arithmeticInput]
  rw [hl,he] at h
  refine ⟨e.regs,?_,?_,?_,?_⟩
  · change Eval unpack _ d _
    rw [show 3*xs.length+9 = (3*(xs.length+1)+3)+(1+(1+1)) by omega]
    exact h
  all_goals simp [e,c,b,a,d,arithmeticInput,StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,
    StackRoutines.transferStacks]

/-- Restoring the sign to the low-order end of the reversed cell uses
two ordinary transfers and one push. No extra scan of the table. -/
private theorem restoreSign_eval (regs : Fin 11 → Bool) (mag : List Bool) :
    ∃ rf, Eval (.seq (transferAt 0 3)
      (.seq (arithmeticAtom (.push 3 8)) (transferAt 3 0)))
      (6*mag.length+10) (arithmeticResult regs mag.reverse)
      (arithmeticResult rf (regs 8::mag).reverse) := by
  let d := arithmeticResult regs mag.reverse
  let a : AData := ⟨readRegs d.regs 0 1 none,StackRoutines.transferStacks 0 3 d.stacks⟩
  let b := (StructuredProgram.Atom.push 3 8 : StructuredProgram.Atom 11 6).eval a
  let e : AData := ⟨readRegs b.regs 0 1 none,StackRoutines.transferStacks 3 0 b.stacks⟩
  have h := Eval.seq (transfer_eval 0 3 d (by decide))
    (Eval.seq (atom_eval (.push 3 8) a) (transfer_eval 3 0 b (by decide)))
  have he : e = arithmeticResult e.regs (regs 8::mag).reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [e,b,a,d,arithmeticResult,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,
      StackRoutines.transferStacks]
  have hd : (d.stacks 0).length = mag.length := by simp [d,arithmeticResult]
  have hb : (b.stacks 3).length = mag.length+1 := by
    simp [b,a,d,arithmeticResult,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,StackRoutines.transferStacks]
  rw [hd,hb,he] at h
  refine ⟨e.regs,?_⟩
  rw [show 6*mag.length+10 = (3*mag.length+3)+(1+(3*(mag.length+1)+3)) by omega]
  exact h

def zeroPorts : CounterForPrograms.Ports 11 6 where
  register := ⟨Fin.castAdd 8,Fin.castAdd_injective 3 8⟩
  counter := 0
  scratch := 3
  counter_ne_scratch := by decide

/-- The actual existing zero-test preserves the magnitude and the saved
sign. The subsequent branch canonicalizes zero before restoring the cell. -/
theorem finish_eval (regs : Fin 11 → Bool) (mag : List Bool) :
    ∃ t rf, Eval finish t (arithmeticResult regs mag.reverse)
      (arithmeticResult rf
        ((if CounterPrograms.isZero mag then false else regs 8)::mag).reverse) ∧
      t ≤ 14*mag.length+18 := by
  let d := arithmeticResult regs mag.reverse
  let a := CounterForPrograms.zeroResult zeroPorts d
  have hz := CounterForPrograms.zero_eval zeroPorts d (by rfl)
  have hst : a.stacks = d.stacks := by
    exact CounterForPrograms.install_stacks_self zeroPorts d false false
      (CounterPrograms.isZero (d.stacks 0)) rfl
  have ha : a = arithmeticResult a.regs mag.reverse :=
    congrArg₂ StructuredProgram.State.mk rfl hst
  have hflag : a.regs 2 = CounterPrograms.isZero mag := by
    have h := CounterForPrograms.install_register zeroPorts d false false
      (CounterPrograms.isZero (d.stacks 0)) (d.stacks 0) [] 2
    simpa [a,CounterForPrograms.zeroResult,zeroPorts,CounterPrograms.counterRegs,
      d,arithmeticResult,isZero_reverse] using h
  have hsign : a.regs 8 = regs 8 := by
    change (embedState zeroPorts.register (CounterForPrograms.stackPorts zeroPorts) d
      (CounterForPrograms.localData false false
        (CounterPrograms.isZero (d.stacks 0)) (d.stacks 0) [])).regs 8 = d.regs 8
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    simp [zeroPorts] at hv
    omega
  have hl : (d.stacks zeroPorts.counter).length = mag.length := by
    simp [d,arithmeticResult,zeroPorts]
  have hports : (CounterForPrograms.stackPorts zeroPorts : Fin 2 → Fin 6) = ![0,3] := by
    funext i
    fin_cases i <;> rfl
  rw [hl] at hz
  have hz' : Eval (.call (ProgramLinking.liftProgram CounterPrograms.zeroProgram
      (Fin.castAdd 8) ![0,3])) (8*mag.length+6) d a := by
    simpa only [CounterForPrograms.zeroCmd, hports, zeroPorts] using hz
  cases hc : CounterPrograms.isZero mag with
  | false =>
    have hf : a.regs 2 = false := by simpa [hc] using hflag
    have hb : Eval (.ite 2 (arithmeticAtom (.set 8 false)) (.base .skip)) 1 a a :=
      .ite_false hf (.base (.skip _))
    obtain ⟨rf,hr⟩ := restoreSign_eval a.regs mag
    rw [← ha,hsign] at hr
    refine ⟨(8*mag.length+6)+(1+(6*mag.length+10)),rf,?_,by omega⟩
    simpa [finish,hc] using Eval.seq hz' (Eval.seq hb hr)
  | true =>
    let b := (StructuredProgram.Atom.set 8 false : StructuredProgram.Atom 11 6).eval a
    have hf : a.regs 2 = true := by simpa [hc] using hflag
    have hb : Eval (.ite 2 (arithmeticAtom (.set 8 false)) (.base .skip)) 2 a b :=
      .ite_true hf (atom_eval (.set 8 false) a)
    have hba : b = arithmeticResult b.regs mag.reverse := by
      apply congrArg₂ StructuredProgram.State.mk rfl
      simpa [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr] using hst
    have hbs : b.regs 8 = false := by
      simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr]
    obtain ⟨rf,hr⟩ := restoreSign_eval b.regs mag
    rw [← hba,hbs] at hr
    refine ⟨(8*mag.length+6)+(2+(6*mag.length+10)),rf,?_,by omega⟩
    simpa [finish,hc] using Eval.seq hz' (Eval.seq hb hr)

/-- Register eight and nine lie outside the recovered unsigned arithmetic
subroutine's register ports. -/
private theorem arithmeticRegs_inj : Function.Injective arithmeticRegs :=
  Fin.castAdd_injective 8 3

private theorem arithmeticRegs_outside (i : Fin 11) (hi : 8 ≤ i.val) :
    ¬ ∃ j, arithmeticRegs j = i := by
  rintro ⟨j,hj⟩
  have hv := congrArg Fin.val hj
  simp [arithmeticRegs] at hv
  omega

private def addPorts : Fin 3 → Fin 6 := ![2,1,0]

/-- Execute the existing unsigned adder with initial carry zero, consume
both operands, and preserve the saved sign. -/
theorem addMagnitude_eval (regs : Fin 11 → Bool) (xs ys : List Bool) :
    ∃ t rf, Eval addMagnitude t (arithmeticOperands regs xs ys)
      (arithmeticResult rf (add xs ys).reverse) ∧
      rf 8 = regs 8 ∧ t ≤ 10*(max xs.length ys.length+1)+1 := by
  let d := arithmeticOperands regs xs ys
  let a := (StructuredProgram.Atom.set 0 false : StructuredProgram.Atom 11 6).eval d
  have ha : a.regs 0 = false := by
    simp [a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  have hs : a.stacks = d.stacks := rfl
  have hp : Function.Injective addPorts := by decide
  have hc : (a.regs ∘ arithmeticRegs) 0 = false := ha
  have hproj : projectState arithmeticRegs addPorts a =
      (⟨a.regs ∘ arithmeticRegs,BinaryPrograms.Add.stackState xs ys []⟩ :
        StructuredProgram.State 8 3) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [projectState,addPorts,hs,d,arithmeticOperands]
  obtain ⟨rr,⟨t,ht,hr⟩⟩ :=
    BinaryPrograms.Add.run (a.regs ∘ arithmeticRegs) xs ys []
  let b : StructuredProgram.State 8 3 :=
    ⟨rr,BinaryPrograms.Add.stackState [] [] (add xs ys).reverse⟩
  have htrace : Trace BinaryPrograms.Add.program t
      ((projectState arithmeticRegs addPorts a).withPC (some BinaryPrograms.Add.program.entry))
      (b.withPC none) := by
    rw [hproj]
    simpa [b,BinaryPrograms.Add.cfg,StructuredProgram.State.withPC,hc,add] using hr
  let e := embedState arithmeticRegs addPorts a b
  have hrun := eval_call_from_state BinaryPrograms.Add.program arithmeticRegs addPorts a
    arithmeticRegs_inj hp htrace
  have he : e = arithmeticResult e.regs (add xs ys).reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · exact embedState_stack arithmeticRegs addPorts a b hp 2
    · exact embedState_stack arithmeticRegs addPorts a b hp 1
    · exact embedState_stack arithmeticRegs addPorts a b hp 0
    all_goals
      have hframe := embedState_stack_frame arithmeticRegs addPorts a b _ (by decide)
      simpa [e,hs,d,arithmeticOperands,arithmeticResult] using hframe
  have hsign : e.regs 8 = regs 8 := by
    rw [show e.regs 8 = a.regs 8 from embedState_register_frame arithmeticRegs
      addPorts a b 8 (arithmeticRegs_outside 8 (by decide))]
    simp [a,d,arithmeticOperands,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr]
  have h := Eval.seq (atom_eval (.set 0 false) d) hrun
  change Eval addMagnitude (1+t) d e at h
  rw [he] at h
  exact ⟨1+t,e.regs,h,hsign,by omega⟩

private theorem copy_eval (src dst : Fin 6) (d : AData)
    (hd : src ≠ dst) (hs : src ≠ 5) (ht : (5 : Fin 6) ≠ dst)
    (hc : d.stacks 5 = []) :
    Eval (copyAt src dst) (7*(d.stacks src).length+5) d
      ⟨readRegs d.regs 0 1 none,StackRoutines.copyStacks src dst d.stacks⟩ :=
  .call _ (ListRegisterProgram.copy_run src dst 5 0 1 hd hs ht (by decide)
    d.regs d.stacks hc)

private def comparePorts : Fin 2 → Fin 6 := ![3,4]

/-- Execute the comparison on copies; the two original operands and
their signs survive for the subsequent subtraction. -/
theorem compareMagnitude_eval (regs : Fin 11 → Bool) (xs ys : List Bool) :
    ∃ rf, Eval compareMagnitude
      ((7*xs.length+5)+(7*ys.length+5)+(10*max xs.length ys.length+6))
      (arithmeticOperands regs xs ys) (arithmeticOperands rf xs ys) ∧
      (rf 0 = true ↔ toNat xs < toNat ys) ∧ rf 8 = regs 8 ∧ rf 9 = regs 9 := by
  let d := arithmeticOperands regs xs ys
  let a : AData := ⟨readRegs d.regs 0 1 none,StackRoutines.copyStacks 2 3 d.stacks⟩
  let b : AData := ⟨readRegs a.regs 0 1 none,StackRoutines.copyStacks 1 4 a.stacks⟩
  have h1 := copy_eval 2 3 d (by decide) (by decide) (by decide) rfl
  have h2 := copy_eval 1 4 a (by decide) (by decide) (by decide) (by rfl)
  have hp : Function.Injective comparePorts := by decide
  obtain ⟨e,he,hcmp,hreg,hframe,hclear⟩ :=
    OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram.compare_call
      arithmeticRegs comparePorts arithmeticRegs_inj hp b
  have hxs : b.stacks (comparePorts 0) = xs := by
    simp [b,a,d,comparePorts,arithmeticOperands,StackRoutines.copyStacks]
  have hys : b.stacks (comparePorts 1) = ys := by
    simp [b,a,d,comparePorts,arithmeticOperands,StackRoutines.copyStacks]
  rw [hxs,hys] at hcmp
  have hbl : (b.stacks (comparePorts 0)).length = xs.length := congrArg List.length hxs
  have hbr : (b.stacks (comparePorts 1)).length = ys.length := congrArg List.length hys
  rw [hbl,hbr] at he
  have h0 : (d.stacks 2).length = xs.length := rfl
  have h1' : (a.stacks 1).length = ys.length := rfl
  rw [h0] at h1
  rw [h1'] at h2
  have hend : e = arithmeticOperands e.regs xs ys := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i
    · rw [hframe 0 (by decide)]; rfl
    · rw [hframe 1 (by decide)]; rfl
    · rw [hframe 2 (by decide)]; rfl
    · exact hclear 0
    · exact hclear 1
    · rw [hframe 5 (by decide)]; rfl
  have h8 := hreg 8 (arithmeticRegs_outside 8 (by decide))
  have h9 := hreg 9 (arithmeticRegs_outside 9 (by decide))
  have h := Eval.seq h1 (Eval.seq h2 he)
  change Eval compareMagnitude _ d e at h
  rw [hend] at h
  refine ⟨e.regs,?_,hcmp,?_,?_⟩
  · simpa only [Nat.add_assoc] using h
  · simpa [b,a,d,arithmeticOperands,readRegs] using h8
  · simpa [b,a,d,arithmeticOperands,readRegs] using h9

#print axioms addMagnitude_eval
#print axioms compareMagnitude_eval
#print axioms addCarry_width
#print axioms subtract_value
#print axioms isZero_reverse
#print axioms unpack_eval
#print axioms finish_eval
end GIR.Complexity.FixedCoefficientUpdate
