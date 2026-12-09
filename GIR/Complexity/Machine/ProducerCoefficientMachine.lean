import GIR.Complexity.Representation.BatchRecordModel
import GIR.Complexity.Representation.SignedArithmetic
import OAI.Algorithms.SubexponentialSAT.ArithmeticCalls
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram

/-! Measured coefficient production, not a structural multiplication
receipt. Magnitudes are source-preserving canonical little-endian words.
Input signs occupy registers 8 and 9, output sign register 10. Arithmetic
and normalization use disjoint low registers. Zero is normalized to the
same unsigned word and nonnegative sign used by TermWords. -/
namespace GIR.Complexity.ProducerCoefficientMachine
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic

abbrev Data := StructuredProgram.State 14 8
abbrev Code := Cmd 14 8

def arithmeticPorts : ArithmeticCalls.Ports 8 where
  left := 0
  right := 1
  out := 2
  work := ⟨![3,4,5,6,7],by decide⟩
  out_ne_left := by decide
  out_ne_right := by decide
  work_ne_left := by decide
  work_ne_right := by decide
  work_ne_out := by decide

def lowRegs : Fin 8 → Fin 14 := Fin.castAdd 6
def normRegs : Fin 3 ↪ Fin 14 := ⟨Fin.castAdd 11,Fin.castAdd_injective 3 11⟩
def normStacks : Fin 3 ↪ Fin 8 := ⟨![2,3,4],by decide⟩

def ready (d : Data) : Prop := ∀ i : Fin 8, 2 ≤ i.val → d.stacks i = []

def magnitudeMul : Code :=
  liftCommand (ArithmeticCalls.multiplyAt arithmeticPorts) 0 2 lowRegs id

def normalize : Code :=
  .call (ProgramLinking.liftProgram CanonicalWordProgram.normalizeUnsignedProgram normRegs normStacks)

def atom (a : StructuredProgram.Atom 14 8) : Code := .base (.atom a)

def signProduct : Code :=
  .seq (atom (.pop 2 11 12))
    (.seq (atom (.peek 2 13 12))
      (.seq (atom (.bor 12 11 12))
        (.seq (atom (.push 2 11))
          (.seq (atom (.bxor 10 8 9)) (atom (.band 10 10 12))))))

def command : Code := .seq magnitudeMul (.seq normalize signProduct)

def signedValue (sign : Bool) (w : List Bool) : Int :=
  if sign then -(BinaryArithmetic.toNat w : Int) else (BinaryArithmetic.toNat w : Int)

theorem magnitudeMul_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data) (w : List Bool), Eval magnitudeMul t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+1 ∧
      BinaryArithmetic.toNat w = BinaryArithmetic.toNat (d.stacks 0) * BinaryArithmetic.toNat (d.stacks 1) ∧
      w.length ≤ (d.stacks 0).length+(d.stacks 1).length+1 ∧
      e.stacks = Function.update d.stacks 2 w ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := projectState lowRegs id d
  have hv : ArithmeticCalls.Valid arithmeticPorts a := by
    refine ⟨hr 2 (by decide),?_⟩
    intro i
    fin_cases i <;> exact hr _ (by decide)
  obtain ⟨t,rf,w,he,hv,hl,ht⟩ := ArithmeticCalls.multiplyAt_eval arithmeticPorts a hv
  let b : ArithmeticCalls.Data 8 := ⟨rf,Function.update a.stacks arithmeticPorts.out w⟩
  let e := embedState lowRegs id d b
  have he' : Eval magnitudeMul (t+1) d e :=
    eval_liftCommand_from_state (ArithmeticCalls.multiplyAt arithmeticPorts) 0 2 lowRegs id d
      (Fin.castAdd_injective 8 6) Function.injective_id he
  refine ⟨t+1,e,w,he',?_,?_,?_,?_,?_,?_⟩
  · exact Nat.add_le_add_right ht 1
  · exact hv
  · exact hl
  · funext i
    exact embedState_stack lowRegs id d b Function.injective_id i
  · exact embedState_register_frame lowRegs id d b 8 (by decide)
  · exact embedState_register_frame lowRegs id d b 9 (by decide)

theorem normalize_eval (d : Data) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ (t : Nat) (e : Data), Eval normalize t d e ∧ t ≤ 17*(d.stacks 2).length+29 ∧
      e.stacks = Function.update d.stacks 2 (binaryNat (BinaryArithmetic.toNat (d.stacks 2))) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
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
  obtain ⟨t,ht,he⟩ := CanonicalWordProgram.normalizeUnsigned_call normRegs normStacks d
    (d.regs ∘ normRegs) (d.stacks 2)
  let b := CanonicalWordProgram.state CanonicalWordProgram.zeroRegs
    (binaryNat (CounterPrograms.value (d.stacks 2))) []
  let e := embedState normRegs normStacks d b
  change Eval normalize t (embedState normRegs normStacks d a) e at he
  rw [hs] at he
  refine ⟨t,e,he,ht,?_,?_,?_⟩
  · funext i
    by_cases hi : i = 2
    · subst i
      have hh := embedState_stack normRegs normStacks d b normStacks.injective 0
      change e.stacks 2 = binaryNat (CounterPrograms.value (d.stacks 2)) at hh
      simpa only [CounterPrograms.value_eq_toNat,Function.update_self] using hh
    rw [Function.update_of_ne hi]
    by_cases h : i = 3
    · subst i
      exact (embedState_stack normRegs normStacks d b normStacks.injective 1).trans h3.symm
    by_cases h' : i = 4
    · subst i
      exact (embedState_stack normRegs normStacks d b normStacks.injective 2).trans h4.symm
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact hi hj.symm
    · exact h hj.symm
    · exact h' hj.symm
  · exact embedState_register_frame normRegs normStacks d b 8 (by decide)
  · exact embedState_register_frame normRegs normStacks d b 9 (by decide)

/-- Six actual bit instructions restore the magnitude and clear a negative
zero. For a canonical magnitude, one true first bit or a nonempty tail
is exactly the nonzero test. -/
theorem signProduct_eval (d : Data) (m : Nat) (hw : d.stacks 2 = binaryNat m) :
    ∃ e : Data, Eval signProduct 6 d e ∧ e.stacks = d.stacks ∧
      e.regs 10 = ((d.regs 8).xor (d.regs 9) && decide (m ≠ 0)) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a := (StructuredProgram.Atom.pop 2 11 12).eval d
  let b := (StructuredProgram.Atom.peek 2 13 12).eval a
  let c := (StructuredProgram.Atom.bor 12 11 12).eval b
  let z := (StructuredProgram.Atom.push 2 11).eval c
  let v := (StructuredProgram.Atom.bxor 10 8 9).eval z
  let e := (StructuredProgram.Atom.band 10 10 12).eval v
  have hrun : Eval signProduct 6 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
        ((Eval.base (StructuredProgram.Eval.atom _ b)).seq
          ((Eval.base (StructuredProgram.Eval.atom _ c)).seq
            ((Eval.base (StructuredProgram.Eval.atom _ z)).seq
              (Eval.base (StructuredProgram.Eval.atom _ v))))))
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
      fin_cases i <;> simp [e,v,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]
    · simp [e,v,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd,hp,← htest]
    · simp [e,v,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]
    · simp [e,v,z,c,b,a,StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,hd]

/-- Actual signed product on preloaded operands, with canonical output,
preserved sources and empty work stacks. This is the multiplication
callback for a future measured polynomial insertion/product loop. -/
theorem command_eval_canonical (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data), Eval command t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+
        17*((d.stacks 0).length+(d.stacks 1).length+1)+36 ∧
      e.stacks = Function.update d.stacks 2
        (binaryNat (BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1))) ∧
      signedValue (e.regs 10) (e.stacks 2) =
        signedValue (d.regs 8) (d.stacks 0)*signedValue (d.regs 9) (d.stacks 1) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 ∧
      e.regs 10 = ((d.regs 8).xor (d.regs 9) &&
        decide (BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1) ≠ 0)) := by
  obtain ⟨t,a,w,ha,ht,hv,hl,hs,h8,h9⟩ := magnitudeMul_eval d hr
  have h3 : a.stacks 3 = [] := by simp [hs,hr 3 (by decide)]
  have h4 : a.stacks 4 = [] := by simp [hs,hr 4 (by decide)]
  have hw : a.stacks 2 = w := by simp [hs]
  obtain ⟨u,b,hb,hu,hbs,hb8,hb9⟩ := normalize_eval a h3 h4
  let m := BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1)
  have hbword : b.stacks 2 = binaryNat m := by simp [hbs,hw,hv,m]
  obtain ⟨e,he,hes,hsign,he8,he9⟩ := signProduct_eval b m hbword
  have heword : e.stacks 2 = binaryNat m := by rw [hes,hbword]
  refine ⟨t+u+6,e,?_,?_,?_,?_,he8.trans (hb8.trans h8),he9.trans (hb9.trans h9),?_⟩
  · simpa only [command,Nat.add_assoc] using ha.seq (hb.seq he)
  · rw [hw] at hu
    omega
  · rw [hes,hbs,hw,hv,hs]
    simp
  · rw [heword,hsign,hb8,hb9,h8,h9]
    unfold signedValue
    rw [BatchRecordModel.binaryNat_toNat]
    by_cases hm : m = 0
    · have hz : BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1) = 0 := hm
      rcases Nat.mul_eq_zero.mp hz with h | h <;> simp [m, h]
    · simp only [hm,ne_eq,not_false_eq_true,decide_true,Bool.and_true]
      cases h8' : d.regs 8 <;> cases h9' : d.regs 9 <;> simp [m,h8',h9'] <;> ring
  · rw [hsign,hb8,hb9,h8,h9]

/-- The signed-value contract is the projection of the canonical command trace. -/
theorem command_eval (d : Data) (hr : ready d) :
    ∃ (t : Nat) (e : Data), Eval command t d e ∧
      t ≤ 100*((d.stacks 0).length+(d.stacks 1).length+1)^2+
        17*((d.stacks 0).length+(d.stacks 1).length+1)+36 ∧
      e.stacks = Function.update d.stacks 2
        (binaryNat (BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1))) ∧
      signedValue (e.regs 10) (e.stacks 2) =
        signedValue (d.regs 8) (d.stacks 0)*signedValue (d.regs 9) (d.stacks 1) ∧
      e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  obtain ⟨t,e,he,ht,hs,hv,h8,h9,_⟩ := command_eval_canonical d hr
  exact ⟨t,e,he,ht,hs,hv,h8,h9⟩

#print axioms magnitudeMul_eval
#print axioms normalize_eval
#print axioms signProduct_eval
#print axioms command_eval_canonical
#print axioms command_eval
end GIR.Complexity.ProducerCoefficientMachine
