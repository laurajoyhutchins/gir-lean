import GIR.Complexity.Machine.CoordinateVectorResources

/-! Measured product of two already separated polynomial terms.
The exponent and coefficient components use disjoint fixed ports.
This is not yet a parser of whole term records or a sparse insertion.
-/
namespace GIR.Complexity.TermPairProduct
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open ProducerCoefficientMachine (signedValue)

abbrev Data := StructuredProgram.State 30 21
abbrev Code := Cmd 30 21

def keyRegs : Fin 16 → Fin 30 := Fin.castAdd 14
def keyStacks : Fin 13 → Fin 21 := Fin.castAdd 8
def coeffRegs : Fin 14 → Fin 30 := Fin.natAdd 16
def coeffStacks : Fin 8 → Fin 21 := Fin.natAdd 13

theorem keyRegs_inj : Function.Injective keyRegs := Fin.castAdd_injective 16 14
theorem keyStacks_inj : Function.Injective keyStacks := Fin.castAdd_injective 13 8
theorem coeffRegs_inj : Function.Injective coeffRegs := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 16+i.val = 16+j.val at hv
  omega
theorem coeffStacks_inj : Function.Injective coeffStacks := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 13+i.val = 13+j.val at hv
  omega

theorem regs_disjoint (i : Fin 16) (j : Fin 14) : keyRegs i ≠ coeffRegs j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 16+j.val at hv
  have hi := i.isLt
  omega

theorem stacks_disjoint (i : Fin 13) (j : Fin 8) : keyStacks i ≠ coeffStacks j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 13+j.val at hv
  have hi := i.isLt
  omega

def keyState (d : Data) := projectState keyRegs keyStacks d
def coefficientState (d : Data) := projectState coeffRegs coeffStacks d

theorem coefficientState_frame (d : Data) (k : CoordinatePairWriter.Data) :
    coefficientState (embedState keyRegs keyStacks d k) = coefficientState d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext j
    exact embedState_register_frame keyRegs keyStacks d k (coeffRegs j)
      (by rintro ⟨i,hi⟩; exact regs_disjoint i j hi)
  · funext j
    exact embedState_stack_frame keyRegs keyStacks d k (coeffStacks j)
      (by rintro ⟨i,hi⟩; exact stacks_disjoint i j hi)

theorem keyState_frame (d : Data) (k : ProducerCoefficientMachine.Data) :
    keyState (embedState coeffRegs coeffStacks d k) = keyState d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register_frame coeffRegs coeffStacks d k (keyRegs i)
      (by rintro ⟨j,hj⟩; exact regs_disjoint i j hj.symm)
  · funext i
    exact embedState_stack_frame coeffRegs coeffStacks d k (keyStacks i)
      (by rintro ⟨j,hj⟩; exact stacks_disjoint i j hj.symm)

def keyCommand : Code :=
  liftCommand CoordinateVectorOutput.command 8 0 keyRegs keyStacks
def coefficientCommand : Code :=
  liftCommand ProducerCoefficientMachine.command 0 2 coeffRegs coeffStacks
def command : Code := .seq keyCommand coefficientCommand

def coefficientBudget (a b : Nat) : Nat :=
  100*(a+b+1)^2+17*(a+b+1)+37

/-- Strengthen the already proved multiplier contract with the exact
physical sign, including canonical positive zero. This reuses the
existing magnitude, normalization and sign instruction traces. -/
theorem canonicalCoefficient (d : ProducerCoefficientMachine.Data)
    (hr : ProducerCoefficientMachine.ready d) :
    ∃ t e, Eval ProducerCoefficientMachine.command t d e ∧
      t ≤ coefficientBudget (d.stacks 0).length (d.stacks 1).length-1 ∧
      e.stacks = Function.update d.stacks 2
        (binaryNat (BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1))) ∧
      e.regs 10 = ((d.regs 8).xor (d.regs 9) &&
        decide (BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1) ≠ 0)) := by
  obtain ⟨t,a,w,ha,ht,hv,hl,hs,h8,h9⟩ :=
    ProducerCoefficientMachine.magnitudeMul_eval d hr
  have h3 : a.stacks 3 = [] := by simp [hs,hr 3 (by decide)]
  have h4 : a.stacks 4 = [] := by simp [hs,hr 4 (by decide)]
  have hw : a.stacks 2 = w := by simp [hs]
  obtain ⟨u,b,hb,hu,hbs,hb8,hb9⟩ := ProducerCoefficientMachine.normalize_eval a h3 h4
  let m := BinaryArithmetic.toNat (d.stacks 0)*BinaryArithmetic.toNat (d.stacks 1)
  have hbword : b.stacks 2 = binaryNat m := by simp [hbs,hw,hv,m]
  obtain ⟨e,he,hes,hsign,_,_⟩ := ProducerCoefficientMachine.signProduct_eval b m hbword
  refine ⟨t+u+6,e,?_,?_,?_,?_⟩
  · simpa only [ProducerCoefficientMachine.command,Nat.add_assoc] using ha.seq (hb.seq he)
  · rw [hw] at hu
    unfold coefficientBudget
    omega
  · rw [hes,hbs,hw,hv,hs]
    simp
  · rw [hsign,hb8,hb9,h8,h9]

/-- Compose the actual key and coefficient machines. The input is split
into canonical coordinate records and preloaded signed magnitudes.
The result retains the exact forward key, both unread key suffixes,
and the exact canonical coefficient magnitude and sign. -/
theorem command_eval (H W : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data) (leftSuffix rightSuffix : List Bool)
    (hl : (keyState d).stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix)
    (hr : (keyState d).stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix)
    (ha : (keyState d).stacks 12 = encodeRecords [])
    (hready : CoordinateVectorLoop.ready (keyState d))
    (hc : ProducerCoefficientMachine.ready (coefficientState d)) :
    ∃ t e, Eval command t d e ∧
      t ≤ CoordinateVectorResources.allowance H W+
        coefficientBudget ((coefficientState d).stacks 0).length
          ((coefficientState d).stacks 1).length ∧
      (keyState e).stacks 0 = InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys) ∧
      (keyState e).stacks 8 = leftSuffix ∧ (keyState e).stacks 9 = rightSuffix ∧
      (keyState e).stacks 12 = [] ∧
      (coefficientState e).stacks = Function.update (coefficientState d).stacks 2
        (binaryNat (BinaryArithmetic.toNat ((coefficientState d).stacks 0)*
          BinaryArithmetic.toNat ((coefficientState d).stacks 1))) ∧
      (coefficientState e).regs 10 =
        (((coefficientState d).regs 8).xor ((coefficientState d).regs 9) &&
          decide (BinaryArithmetic.toNat ((coefficientState d).stacks 0)*
            BinaryArithmetic.toNat ((coefficientState d).stacks 1) ≠ 0)) := by
  obtain ⟨t,k,ht,hb,h0,h8,h9,h12⟩ :=
    CoordinateVectorOutput.command_eval xs ys hlen (keyState d) leftSuffix rightSuffix hl hr ha hready
  let a := embedState keyRegs keyStacks d k
  have ha' := eval_liftCommand_from_state CoordinateVectorOutput.command 8 0
    keyRegs keyStacks d keyRegs_inj keyStacks_inj ht
  have hcf : coefficientState a = coefficientState d := coefficientState_frame d k
  have hk : keyState a = k := projectState_embed keyRegs keyStacks d k keyRegs_inj keyStacks_inj
  have hc' : ProducerCoefficientMachine.ready (coefficientState a) := by rw [hcf]; exact hc
  obtain ⟨u,c,hu,hcost,hstk,hsgn⟩ := canonicalCoefficient (coefficientState a) hc'
  let e := embedState coeffRegs coeffStacks a c
  have he := eval_liftCommand_from_state ProducerCoefficientMachine.command 0 2
    coeffRegs coeffStacks a coeffRegs_inj coeffStacks_inj hu
  have hek : keyState e = k := (keyState_frame a c).trans hk
  have hec : coefficientState e = c :=
    projectState_embed coeffRegs coeffStacks a c coeffRegs_inj coeffStacks_inj
  have hb' := CoordinateVectorResources.time_le H W xs ys hlen hw hx hy
  rw [hcf] at hcost hstk hsgn
  have hpositive : 0 < coefficientBudget ((coefficientState d).stacks 0).length
      ((coefficientState d).stacks 1).length := by unfold coefficientBudget; omega
  refine ⟨(t+1)+(u+1),e,ha'.seq he,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [hek]; exact h0
  · rw [hek]; exact h8
  · rw [hek]; exact h9
  · rw [hek]; exact h12
  · rw [hec]; exact hstk
  · rw [hec]; exact hsgn

#print axioms coefficientState_frame
#print axioms keyState_frame
#print axioms canonicalCoefficient
#print axioms command_eval
end GIR.Complexity.TermPairProduct
