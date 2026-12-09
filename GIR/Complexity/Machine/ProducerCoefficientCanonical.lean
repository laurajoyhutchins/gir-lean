import GIR.Complexity.Machine.ProducerCoefficientAddition

/-! Canonicalize a measured signed coefficient result in place before
sparse insertion. The original operands and signs stay on their ports.
The zero test inspects the canonical word, not an uncharged decoded Nat. -/
namespace GIR.Complexity.ProducerCoefficientCanonical
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic
open ProducerCoefficientMachine (Data Code ready atom signedValue normRegs normStacks normalize)

/-- The existing normalization call cannot touch the result sign. -/
theorem normalize_sign_frame (d e : Data) (t : Nat)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (he : Eval normalize t d e) : e.regs 10 = d.regs 10 := by
  let a := CanonicalWordProgram.state (d.regs ∘ normRegs) (d.stacks 2) []
  have hs : embedState normRegs normStacks d a = d := by
    apply embedState_eq_of_ports normRegs normStacks d d a normRegs.injective normStacks.injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i
      · rfl
      · exact h3
      · exact h4
    · intro i hi; rfl
  obtain ⟨u,_,hu⟩ := CanonicalWordProgram.normalizeUnsigned_call normRegs normStacks d
    (d.regs ∘ normRegs) (d.stacks 2)
  let b := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
    (binaryNat (CounterPrograms.value (d.stacks 2))) []
  let x := embedState normRegs normStacks d b
  change Eval normalize u (embedState normRegs normStacks d a) x at hu
  rw [hs] at hu
  have h := Eval.final_unique 2 he hu
  rw [h]
  exact embedState_register_frame normRegs normStacks d b 10 (by decide)

def clearNegativeZero : Code :=
  .seq (atom (.pop 2 11 12))
    (.seq (atom (.peek 2 13 12))
      (.seq (atom (.bor 12 11 12))
        (.seq (atom (.push 2 11)) (atom (.band 10 10 12)))))

/-- Five actual instructions restore the word and erase a negative-zero
sign. All other stack ports and both original input signs are unchanged. -/
theorem clearNegativeZero_eval (d : Data) (m : Nat) (hw : d.stacks 2 = binaryNat m) :
    ∃ e : Data, Eval clearNegativeZero 5 d e ∧ e.stacks = d.stacks ∧
      e.regs 10 = (d.regs 10 && decide (m ≠ 0)) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := (StructuredProgram.Atom.pop 2 11 12).eval d
  let b := (StructuredProgram.Atom.peek 2 13 12).eval a
  let c := (StructuredProgram.Atom.bor 12 11 12).eval b
  let z := (StructuredProgram.Atom.push 2 11).eval c
  let e := (StructuredProgram.Atom.band 10 10 12).eval z
  have hrun : Eval clearNegativeZero 5 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
        ((Eval.base (StructuredProgram.Eval.atom _ b)).seq
          ((Eval.base (StructuredProgram.Eval.atom _ c)).seq
            (Eval.base (StructuredProgram.Eval.atom _ z)))))
  have hn := binaryNat_ne_nil m
  cases hword : binaryNat m with
  | nil => exact (hn hword).elim
  | cons bit tail =>
    have hd : d.stacks 2 = bit::tail := by simpa only [hword] using hw
    have htest : (bit || !tail.isEmpty) = decide (m ≠ 0) := by
      have hv := BatchRecordModel.binaryNat_toNat m
      rw [hword] at hv
      cases tail with
      | nil =>
        cases bit <;> simp [BinaryArithmetic.toNat,bitVal] at hv ⊢ <;> omega
      | cons j js =>
        have hm : m ≠ 0 := by intro h; rw [h,binaryNat_zero] at hword; cases hword
        simp [hm]
    have hp : tail.head?.isSome = !tail.isEmpty := by cases tail <;> rfl
    refine ⟨e,hrun,?_,?_,?_,?_⟩
    · funext i
      fin_cases i <;> simp [e,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]
    · simp [e,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd,hp,← htest]
    · simp [e,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]
    · simp [e,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]

def canonicalize : Code := .seq normalize clearNegativeZero

/-- The resulting magnitude is canonical and the sign is false on zero.
The entire normalization and zero test are measured finite instructions. -/
theorem canonicalize_eval (d : Data) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ (t : Nat) (e : Data), Eval canonicalize t d e ∧
      t ≤ 17*(d.stacks 2).length+34 ∧
      e.stacks = Function.update d.stacks 2 (binaryNat (BinaryArithmetic.toNat (d.stacks 2))) ∧
      e.regs 10 = (d.regs 10 && decide (BinaryArithmetic.toNat (d.stacks 2) ≠ 0)) ∧
      signedValue (e.regs 10) (e.stacks 2) = signedValue (d.regs 10) (d.stacks 2) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  obtain ⟨t,a,ha,ht,hs,h8,h9⟩ := ProducerCoefficientMachine.normalize_eval d h3 h4
  have h10 := normalize_sign_frame d a t h3 h4 ha
  let m := BinaryArithmetic.toNat (d.stacks 2)
  have hw : a.stacks 2 = binaryNat m := by simp [hs,m]
  obtain ⟨e,he,hes,hsign,he8,he9⟩ := clearNegativeZero_eval a m hw
  have hout : e.stacks 2 = binaryNat m := by rw [hes,hw]
  refine ⟨t+5,e,ha.seq he,by omega,hes.trans hs,?_,?_,he8.trans h8,he9.trans h9⟩
  · rw [hsign,h10]
  · rw [hout,hsign,h10]
    unfold signedValue
    rw [BatchRecordModel.binaryNat_toNat]
    change (if d.regs 10 && decide (m ≠ 0) then -(m : Int) else (m : Int)) =
      (if d.regs 10 then -(m : Int) else (m : Int))
    by_cases hm : m = 0 <;> simp [hm]

def command : Code := .seq ProducerCoefficientAddition.rawCommand canonicalize

/-- Signed addition with the exact canonical magnitude format and a
nonnegative zero. This boundary is suitable for cancellation and
framing, but does not perform either list insertion or record writing. -/
theorem command_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data) (m : Nat), Eval command t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+
        134*((d.stacks 0).length+(d.stacks 1).length+1)+59 ∧
      e.stacks = Function.update d.stacks 2 (binaryNat m) ∧
      signedValue (e.regs 10) (e.stacks 2) =
        signedValue (d.regs 8) (d.stacks 0)+signedValue (d.regs 9) (d.stacks 1) ∧
      (m = 0 → e.regs 10 = false) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  obtain ⟨t,a,w,ha,ht,hs,hl,hval,h8,h9⟩ := ProducerCoefficientAddition.rawCommand_eval d hr
  have h3 : a.stacks 3 = [] := by simp [hs,hr 3 (by decide)]
  have h4 : a.stacks 4 = [] := by simp [hs,hr 4 (by decide)]
  have hw : a.stacks 2 = w := by simp [hs]
  obtain ⟨u,e,he,hu,hes,hsign,hev,he8,he9⟩ := canonicalize_eval a h3 h4
  refine ⟨t+u,e,BinaryArithmetic.toNat w,ha.seq he,?_,?_,?_,?_,he8.trans h8,he9.trans h9⟩
  · rw [hw] at hu
    omega
  · rw [hes,hw,hs]
    simp
  · rw [hev,hw]
    exact hval
  · intro hz
    rw [hsign,hw,hz]
    simp

#print axioms normalize_sign_frame
#print axioms clearNegativeZero_eval
#print axioms canonicalize_eval
#print axioms command_eval
end GIR.Complexity.ProducerCoefficientCanonical
