import GIR.Complexity.Machine.FixedCoefficientUpdate
import Mathlib.Tactic.FinCases

/-! Measured refinement of the actual signed cell service. The arithmetic
word lemmas concern the recovered unsigned data routines; the Eval lemmas
concern the fixed linked commands, not host arithmetic. -/
namespace GIR.Complexity.FixedCoefficientUpdate
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BitProgram
open BinaryArithmetic
open GIR.Complexity.FixedCoefficientArithmetic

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
  change Eval unpack _ d e at h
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
  change Eval (.seq (transferAt 0 3) (.seq (arithmeticAtom (.push 3 8)) (transferAt 3 0))) _ d e at h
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
    change Eval (.call (ProgramLinking.liftProgram CounterPrograms.zeroProgram (zeroPorts.register : Fin 3 → Fin 11) (CounterForPrograms.stackPorts zeroPorts : Fin 2 → Fin 6))) _ _ _ at hz
    rw [hports] at hz
    exact hz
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
        StructuredProgram.State.ofCfg,execInstr,d,arithmeticResult] using hst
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
    have hc' : a.regs (arithmeticRegs 0) = false := hc
    change Trace BinaryPrograms.Add.program t ((⟨a.regs ∘ arithmeticRegs, BinaryPrograms.Add.stackState xs ys []⟩ : StructuredProgram.State 8 3).withPC (some 0)) (b.withPC none)
    simpa [b,BinaryPrograms.Add.cfg,StructuredProgram.State.withPC,hc',add] using hr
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
    · exact (embedState_stack_frame arithmeticRegs addPorts a b 3 (by decide)).trans rfl
    · exact (embedState_stack_frame arithmeticRegs addPorts a b 4 (by decide)).trans rfl
    · exact (embedState_stack_frame arithmeticRegs addPorts a b 5 (by decide)).trans rfl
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
    · exact (hframe 0 (by decide)).trans rfl
    · exact (hframe 1 (by decide)).trans rfl
    · exact (hframe 2 (by decide)).trans rfl
    · exact hclear 0
    · exact hclear 1
    · exact (hframe 5 (by decide)).trans rfl
  have h8 := hreg 8 (arithmeticRegs_outside 8 (by decide))
  have h9 := hreg 9 (arithmeticRegs_outside 9 (by decide))
  have h := Eval.seq h1 (Eval.seq h2 he)
  change Eval compareMagnitude _ d e at h
  rw [hend] at h
  refine ⟨e.regs,?_,hcmp,?_,?_⟩
  · simpa only [Nat.add_assoc] using h
  · simpa [b,a,d,arithmeticOperands,readRegs] using h8
  · simpa [b,a,d,arithmeticOperands,readRegs] using h9

/-- The fixed unsigned subtraction is called with the larger operand on
its left port. Its result is reversed once into the common output port. -/
theorem subtractMagnitude_eval (rightLarger : Bool) (regs : Fin 11 → Bool)
    (xs ys : List Bool) (hl : xs.length = ys.length) :
    let big := if rightLarger then ys else xs
    let small := if rightLarger then xs else ys
    let mag := (ModularArithmetic.subCarry false big small).1
    ∃ t rf, Eval (subtractMagnitude rightLarger) t
      (arithmeticOperands regs xs ys) (arithmeticResult rf mag.reverse) ∧
      rf 8 = (if rightLarger then regs 9 else regs 8) ∧
      t ≤ 18*xs.length+11 := by
  dsimp only
  let d := arithmeticOperands regs xs ys
  let a := if rightLarger then
    (StructuredProgram.Atom.copy 8 9 : StructuredProgram.Atom 11 6).eval d else d
  let b := (StructuredProgram.Atom.set 0 false : StructuredProgram.Atom 11 6).eval a
  let left : Fin 6 := if rightLarger then 1 else 2
  let right : Fin 6 := if rightLarger then 2 else 1
  let ports : Fin 3 → Fin 6 := ![left,right,3]
  let big := if rightLarger then ys else xs
  let small := if rightLarger then xs else ys
  let mag := (ModularArithmetic.subCarry false big small).1
  have hp : Function.Injective ports := by cases rightLarger <;> decide
  have hchoose : Eval (if rightLarger then arithmeticAtom (.copy 8 9) else .base .skip)
      (if rightLarger then 1 else 0) d a := by
    cases rightLarger
    · exact .base (.skip _)
    · exact atom_eval (.copy 8 9) d
  have hs : b.stacks = d.stacks := by cases rightLarger <;> rfl
  have hc : (b.regs ∘ arithmeticRegs) 0 = false := by
    simp [b,arithmeticRegs,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  have hsign : b.regs 8 = (if rightLarger then regs 9 else regs 8) := by
    cases rightLarger <;> simp [b,a,d,arithmeticOperands,StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr]
  have hproj : projectState arithmeticRegs ports b =
      (⟨b.regs ∘ arithmeticRegs,ModularPrograms.operandStacks big small []⟩ :
        StructuredProgram.State 8 3) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> cases rightLarger <;>
      simp [projectState,ports,left,right,big,small,hs,d,arithmeticOperands,
        ModularPrograms.operandStacks]
  have hlen : big.length = small.length := by
    cases rightLarger <;> simp [big,small,hl]
  have hbig : big.length = xs.length := by cases rightLarger <;> simp [big,hl]
  obtain ⟨rr,hr,_⟩ := ModularPrograms.subtractLE_correct
    (b.regs ∘ arithmeticRegs) big small hlen
  let out : StructuredProgram.State 8 3 :=
    ⟨rr,ModularPrograms.operandStacks mag [] []⟩
  have htrace : Trace ModularPrograms.subtractLEProgram (15*big.length+6)
      ((projectState arithmeticRegs ports b).withPC (some ModularPrograms.subtractLEProgram.entry))
      (out.withPC none) := by
    rw [hproj]
    have hc' : b.regs (arithmeticRegs 0) = false := hc
    simpa [out,mag,hc',StructuredProgram.State.withPC] using hr
  let e := embedState arithmeticRegs ports b out
  have hrun := eval_call_from_state ModularPrograms.subtractLEProgram arithmeticRegs ports b
    arithmeticRegs_inj hp htrace
  have heleft : e.stacks left = mag := embedState_stack arithmeticRegs ports b out hp 0
  have heright : e.stacks right = [] := embedState_stack arithmeticRegs ports b out hp 1
  have he3 : e.stacks 3 = [] := embedState_stack arithmeticRegs ports b out hp 2
  have he0 : e.stacks 0 = [] := by
    rw [show e.stacks 0 = b.stacks 0 from embedState_stack_frame arithmeticRegs ports b out 0
      (by cases rightLarger <;> decide), hs]
    rfl
  have he4 : e.stacks 4 = [] := by
    rw [show e.stacks 4 = b.stacks 4 from embedState_stack_frame arithmeticRegs ports b out 4
      (by cases rightLarger <;> decide), hs]
    rfl
  have he5 : e.stacks 5 = [] := by
    rw [show e.stacks 5 = b.stacks 5 from embedState_stack_frame arithmeticRegs ports b out 5
      (by cases rightLarger <;> decide), hs]
    rfl
  let z : AData := ⟨readRegs e.regs 0 1 none,StackRoutines.transferStacks left 0 e.stacks⟩
  have hz := transfer_eval left 0 e (by cases rightLarger <;> decide)
  have hmaglen : mag.length = xs.length :=
    (ModularArithmetic.subCarry_length false big small hlen).trans hbig
  rw [heleft,hmaglen] at hz
  have hzstate : z = arithmeticResult z.regs mag.reverse := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> cases rightLarger <;>
      simp_all [z,left,right,arithmeticResult,StackRoutines.transferStacks]
  have hzsign : z.regs 8 = (if rightLarger then regs 9 else regs 8) := by
    have he8 := embedState_register_frame arithmeticRegs ports b out 8
      (arithmeticRegs_outside 8 (by decide))
    simpa [z,readRegs,e,he8] using hsign
  rw [hbig] at hrun
  have h := Eval.seq hchoose (Eval.seq (atom_eval (.set 0 false) a) (Eval.seq hrun hz))
  change Eval (subtractMagnitude rightLarger) _ d z at h
  rw [hzstate] at h
  refine ⟨_,z.regs,h,hzsign,?_⟩
  cases rightLarger <;> simp <;> omega

/-- The two signs are supplied separately from the magnitude bits.
This is the single magnitude-service contract used by final restoration. -/
theorem magnitude_eval (regs : Fin 11 → Bool) (sx sy : Bool) (xs ys : List Bool)
    (hl : xs.length = ys.length)
    (hf : toNat xs + toNat ys < 2^xs.length)
    (hx : regs 8 = sx) (hy : regs 9 = sy) (hs : regs 10 = (sx ^^ sy)) :
    ∃ t rf mag,
      Eval (.ite 10 subtractOrdered addMagnitude) t (arithmeticOperands regs xs ys)
        (arithmeticResult rf mag.reverse) ∧
      mag.length = xs.length ∧
      toNat mag = GIR.Complexity.FixedCoefficientArithmetic.sumMagnitude sx sy (toNat xs) (toNat ys) ∧
      rf 8 = (if sx = sy then sx else if toNat xs < toNat ys then sy else sx) ∧
      t ≤ 43*xs.length+30 := by
  by_cases hsame : sx = sy
  · have htest : regs 10 = false := by rw [hs,hsame]; cases sy <;> rfl
    obtain ⟨t,rf,he,hsg,ht⟩ := addMagnitude_eval regs xs ys
    have hw : (add xs ys).length = xs.length :=
      addCarry_width false xs ys hl (by simpa using hf)
    rw [← hl, Nat.max_self] at ht
    refine ⟨t+1,rf,add xs ys,.ite_false htest he,hw,?_,?_,by omega⟩
    · simp [sumMagnitude,hsame]
    · simpa [hsame,hx] using hsg
  · have htest : regs 10 = true := by
      rw [hs]
      cases sx <;> cases sy <;> simp_all
    obtain ⟨rr,hcmp,hlt,h8,h9⟩ := compareMagnitude_eval regs xs ys
    by_cases hless : toNat xs < toNat ys
    · have hbranch : rr 0 = true := hlt.mpr hless
      obtain ⟨t,rf,he,hsg,ht⟩ := subtractMagnitude_eval true rr xs ys hl
      dsimp at he hsg
      let mag := (ModularArithmetic.subCarry false ys xs).1
      have hw : mag.length = xs.length :=
        (ModularArithmetic.subCarry_length false ys xs hl.symm).trans hl.symm
      have hv : toNat mag = toNat ys - toNat xs := subtract_value ys xs hl.symm (by omega)
      have h : Eval subtractOrdered _ (arithmeticOperands regs xs ys)
          (arithmeticResult rf mag.reverse) := Eval.seq hcmp (Eval.ite_true hbranch he)
      have hh : Eval (.ite 10 subtractOrdered addMagnitude) _ _ _ := .ite_true htest h
      refine ⟨_,rf,mag,hh,hw,?_,?_,?_⟩
      · simp [sumMagnitude,hsame,hless,hv]
      · simpa [hsame,hless,h9,hy] using hsg
      · rw [← hl, Nat.max_self]
        omega
    · have hbranch : rr 0 = false := by
        cases h : rr 0 <;> simp_all
      obtain ⟨t,rf,he,hsg,ht⟩ := subtractMagnitude_eval false rr xs ys hl
      dsimp at he hsg
      let mag := (ModularArithmetic.subCarry false xs ys).1
      have hw : mag.length = xs.length := ModularArithmetic.subCarry_length false xs ys hl
      have hv : toNat mag = toNat xs - toNat ys := subtract_value xs ys hl (by omega)
      have h : Eval subtractOrdered _ (arithmeticOperands regs xs ys)
          (arithmeticResult rf mag.reverse) := Eval.seq hcmp (Eval.ite_false hbranch he)
      have hh : Eval (.ite 10 subtractOrdered addMagnitude) _ _ _ := .ite_true htest h
      refine ⟨_,rf,mag,hh,hw,?_,?_,?_⟩
      · simp [sumMagnitude,hsame,hless,hv]
      · simpa [hsame,hless,h8,hx] using hsg
      · rw [← hl, Nat.max_self]
        omega

private theorem decodeCoord_eq_toNat (xs : List Bool) :
    GIR.Complexity.decodeCoord xs = toNat xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [GIR.Complexity.decodeCoord,ih]

/-- Complete signed-cell arithmetic trace, with the exact width admitted
by the existing coefficient mass reservation. There is no free arithmetic
callback in this theorem. -/
theorem signedAdd_eval (regs : Fin 11 → Bool) (sx sy : Bool) (xs ys : List Bool)
    (hl : xs.length = ys.length) (hf : toNat xs + toNat ys < 2^xs.length) :
    ∃ t rf, Eval signedAdd t (arithmeticInput regs (sx::xs) (sy::ys))
      (arithmeticResult rf
        (GIR.Complexity.FixedCoefficientTape.encodeCell xs.length
          (GIR.Complexity.FixedCoefficientArithmetic.signed sx (toNat xs) +
           GIR.Complexity.FixedCoefficientArithmetic.signed sy (toNat ys))).reverse) ∧
      t ≤ 60*xs.length+57 := by
  obtain ⟨r,hu,hx,hy,hs⟩ := unpack_eval regs sx sy xs ys
  obtain ⟨t,r',mag,hm,hw,hv,hsg,ht⟩ := magnitude_eval r sx sy xs ys hl hf hx hy hs
  obtain ⟨u,rf,hf',hb⟩ := finish_eval r' mag
  have hz : CounterPrograms.isZero mag = decide
      (sumMagnitude sx sy (toNat xs) (toNat ys) = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [CounterPrograms.isZero_eq_true_iff,CounterPrograms.value_eq_toNat,hv,decide_eq_true_eq]
  have hsign : (if CounterPrograms.isZero mag then false else r' 8) =
      sumSign sx sy (toNat xs) (toNat ys) := by
    rw [hz,hsg]
    simp [sumSign]
  have henc := finishCell_refines xs.length sx sy (toNat xs) (toNat ys) mag hw
    (by rw [decodeCoord_eq_toNat,hv])
  rw [hsign,henc] at hf'
  have h := Eval.seq hu (Eval.seq hm hf')
  refine ⟨_,rf,h,?_⟩
  rw [hw] at hb
  omega

/-- The signed machine consumes and produces the existing canonical cell
codec. The fit premise is discharged by scatterOperands_fit. -/
theorem signedAdd_encoded_eval (regs : Fin 11 → Bool) (w : Nat) (x y : Int)
    (hfit : x.natAbs+y.natAbs < 2^w) :
    ∃ t rf, Eval signedAdd t
      (arithmeticInput regs (GIR.Complexity.FixedCoefficientTape.encodeCell w x)
        (GIR.Complexity.FixedCoefficientTape.encodeCell w y))
      (arithmeticResult rf (GIR.Complexity.FixedCoefficientTape.encodeCell w (x+y)).reverse) ∧
      t ≤ 60*w+57 := by
  have hx : x.natAbs < 2^w := by omega
  have hy : y.natAbs < 2^w := by omega
  let xs := GIR.Complexity.encodeCoord w x.natAbs
  let ys := GIR.Complexity.encodeCoord w y.natAbs
  have hlx : xs.length = w := GIR.Complexity.encodeCoord_length _ _
  have hly : ys.length = w := GIR.Complexity.encodeCoord_length _ _
  have hvx : toNat xs = x.natAbs := by
    rw [← decodeCoord_eq_toNat]
    exact GIR.Complexity.decode_encodeCoord _ _ hx
  have hvy : toNat ys = y.natAbs := by
    rw [← decodeCoord_eq_toNat]
    exact GIR.Complexity.decode_encodeCoord _ _ hy
  obtain ⟨t,rf,he,ht⟩ := signedAdd_eval regs (decide (x < 0)) (decide (y < 0))
    xs ys (hlx.trans hly.symm) (by rw [hlx,hvx,hvy]; exact hfit)
  rw [hlx,hvx,hvy,signed_encoded,signed_encoded] at he
  rw [hlx] at ht
  exact ⟨t,rf,he,ht⟩

open GIR.Complexity in
/-- Width-directed padding is exactly the existing fixed-width codec,
even when the raw product contains surplus high zero bits. No
normalization pass is needed to identify its low-width result. -/
theorem padTo_encoded (shape word : List Bool) :
    ModularArithmetic.padTo shape word =
      GIR.Complexity.encodeCoord shape.length (GIR.Complexity.decodeCoord word) := by
  induction shape generalizing word with
  | nil => rfl
  | cons a shape ih =>
    cases word with
    | nil => simp [ModularArithmetic.padTo, encodeCoord, decodeCoord, ih]
    | cons b bs =>
      cases b
      · change false :: ModularArithmetic.padTo shape bs =
          ((0+2*decodeCoord bs)%2 == 1) :: encodeCoord shape.length ((0+2*decodeCoord bs)/2)
        rw [ih, show (0+2*decodeCoord bs)%2 = 0 by omega,
          show (0+2*decodeCoord bs)/2 = decodeCoord bs by omega]
        rfl
      · change true :: ModularArithmetic.padTo shape bs =
          ((1+2*decodeCoord bs)%2 == 1) :: encodeCoord shape.length ((1+2*decodeCoord bs)/2)
        rw [ih, show (1+2*decodeCoord bs)%2 = 1 by omega,
          show (1+2*decodeCoord bs)/2 = decodeCoord bs by omega]
        rfl

/-- The existing width-directed program consumes the shape and at most
that many input bits. Expose its actual residual input instead of
requiring the raw multiplication word to be canonical. No new machine
or storage allocation is introduced. The caller must clear any residual
scratch using the shared clear routine. -/
theorem padding_prefix_trace (regs : Fin 8 → Bool) (shape word output : List Bool) :
    ∃ rf, Trace ModularPrograms.paddingProgram (4*shape.length+3)
      (ModularPrograms.paddingCfg (some 0) regs shape word output)
      (ModularPrograms.paddingCfg none rf [] (word.drop shape.length)
        ((ModularArithmetic.padTo shape word).reverse++output)) ∧
      rf 0 = regs 0 := by
  induction shape generalizing regs word output with
  | nil =>
    have hstack : Function.update (ModularPrograms.operandStacks [] word output)
        (0 : Fin 3) [] = ModularPrograms.operandStacks [] word output := by
      funext i
      fin_cases i <;> simp [ModularPrograms.operandStacks]
    refine ⟨readRegs regs 1 3 none,?_,by simp [readRegs]⟩
    apply OAI.Algorithms.SubexponentialSAT.Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, ModularPrograms.paddingProgram, execInstr,
      ModularPrograms.paddingCfg, readRegs, hstack, ModularArithmetic.padTo,
      Function.update_apply]
  | cons bit shape ih =>
    cases word with
    | nil =>
      obtain ⟨rf,hr,hreg⟩ := ih (ModularPrograms.paddingRegs regs bit []) [] (false::output)
      have h := (ModularPrograms.padding_round regs bit shape [] output).trans hr
      refine ⟨rf,?_,?_⟩
      · convert h using 1 <;> simp [ModularArithmetic.padTo,List.reverse_cons,List.append_assoc] <;> omega
      · simpa [ModularPrograms.paddingRegs,readRegs] using hreg
    | cons b word =>
      obtain ⟨rf,hr,hreg⟩ :=
        ih (ModularPrograms.paddingRegs regs bit (b::word)) word (b::output)
      have h := (ModularPrograms.padding_round regs bit shape (b::word) output).trans hr
      refine ⟨rf,?_,?_⟩
      · convert h using 1 <;> simp [ModularArithmetic.padTo,List.reverse_cons,List.append_assoc] <;> omega
      · simpa [ModularPrograms.paddingRegs,readRegs] using hreg

/-- Exact signed-product magnitude endpoint of the existing padding
program. The high residual bits are outside the result and are not
silently treated as cleared. The existing mass reservation prevents
significant-bit loss. -/
theorem product_padding_trace (regs : Fin 8 → Bool) (shape word : List Bool)
    (x y : Nat) (hvalue : toNat word = x*y) (hfit : x*y < 2^shape.length) :
    ∃ rf, Trace ModularPrograms.paddingProgram (4*shape.length+3)
      (ModularPrograms.paddingCfg (some 0) regs shape word [])
      (ModularPrograms.paddingCfg none rf [] (word.drop shape.length)
        (GIR.Complexity.encodeCoord shape.length (x*y)).reverse) ∧
      GIR.Complexity.decodeCoord (GIR.Complexity.encodeCoord shape.length (x*y)) = x*y ∧
      rf 0 = regs 0 := by
  obtain ⟨rf,he,hr⟩ := padding_prefix_trace regs shape word []
  rw [padTo_encoded, decodeCoord_eq_toNat, hvalue, List.append_nil] at he
  exact ⟨rf,he,GIR.Complexity.decode_encodeCoord _ _ hfit,hr⟩

#print axioms padTo_encoded
#print axioms padding_prefix_trace
#print axioms product_padding_trace

#print axioms signedAdd_encoded_eval
#print axioms subtractMagnitude_eval
#print axioms magnitude_eval
#print axioms signedAdd_eval
#print axioms addMagnitude_eval
#print axioms compareMagnitude_eval
#print axioms addCarry_width
#print axioms subtract_value
#print axioms isZero_reverse
#print axioms unpack_eval
#print axioms finish_eval
end GIR.Complexity.FixedCoefficientUpdate
