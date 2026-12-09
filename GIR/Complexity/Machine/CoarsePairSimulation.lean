import GIR.Complexity.Machine.CoarseSimulation
import GIR.Complexity.Machine.MeasuredPairInsertion
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Bridge the actual measured signed term-pair product and sparse
insertion to the common polynomial macro allowance. No new arithmetic
or insertion command is introduced. The caller still supplies the
proved degree, mass, record width and accumulator invariants. -/
namespace GIR.Complexity.CoarseSimulation

open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls

/-- The actual pair allowance has degree at most three in a common
dimension. The diagonal calculation is deliberately not optimized. -/
theorem pair_allowance_le (H W C D L K N M : Nat)
    (hH : H ≤ M) (hW : W ≤ M) (hC : C ≤ M) (hD : D ≤ M)
    (hL : L ≤ M) (hK : K ≤ M) (hN : N ≤ M) :
    MeasuredPairInsertion.allowance H W C D L K N ≤ 10000*(M+1)^3 := by
  have hm : MeasuredPairInsertion.allowance H W C D L K N ≤
      MeasuredPairInsertion.allowance M M M M M M M := by
    unfold MeasuredPairInsertion.allowance TermProductPreparation.uniformBudget
      TermProductPreparation.inputWidth CoordinateVectorResources.allowance
      CoordinateVectorResources.perCoordinate CoordinateAddition.budget
      TermPairProduct.coefficientBudget InsertionResources.timeAllowance
      InsertionResources.workAllowance InsertionResources.recordWidth
    gcongr
  have he : MeasuredPairInsertion.allowance M M M M M M M =
      1200*M^3+7001*M^2+12519*M+8103 := by
    unfold MeasuredPairInsertion.allowance TermProductPreparation.uniformBudget
      TermProductPreparation.inputWidth CoordinateVectorResources.allowance
      CoordinateVectorResources.perCoordinate CoordinateAddition.budget
      TermPairProduct.coefficientBudget InsertionResources.timeAllowance
      InsertionResources.workAllowance InsertionResources.recordWidth
    ring
  have h : (M+1)^3 = M^3+3*M^2+3*M+1 := by ring
  apply hm.trans
  rw [he,h]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

/-- Two additional units in the common dimension absorb the larger
cubic coefficient into the existing fifth-power macro allowance. -/
theorem pair_to_common (M X : Nat) (hX : M+2 ≤ X) :
    10000*(M+1)^3 ≤ 3000*X^5 := by
  have hx : M+1 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have h4 : 4 ≤ X^2 := Nat.pow_le_pow_left h2 2
  have h : 10000 ≤ 3000*X^2 := by omega
  calc
    _ ≤ 10000*X^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3)
    _ ≤ (3000*X^2)*X^3 := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add]

/-- One real measured pair block with the same canonical output and
clean workspace as the qualified #166 execution. It consumes its two
input records; the operand replay loop remains a separate block. -/
theorem pair_block (H W C D L K N M X : Nat)
    (xs ys : List Nat) (c v : Int) (p : Poly) (d : TermProductRouting.Data)
    (hd : MeasuredPairInsertion.ready p d)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (hc : c.natAbs ≤ 2^C) (hv : v.natAbs ≤ 2^C)
    (hz : (c*v).natAbs ≤ 2^D)
    (hp : ∀ t ∈ p, t.2.natAbs ≤ 2^D)
    (hL : ∀ t ∈ p, (termWords binaryNat t).payload.length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).length ≤ K)
    (hN : p.length ≤ N)
    (hHM : H ≤ M) (hWM : W ≤ M) (hCM : C ≤ M) (hDM : D ≤ M)
    (hLM : L ≤ M) (hKM : K ≤ M) (hNM : N ≤ M) (hX : M+2 ≤ X) :
    ∃ t e, MacroCmd.Run (localAllowance 3000 5 X)
        (.block MeasuredPairInsertion.command) 1 t d e ∧
      MeasuredPairInsertion.ready (insertTerm (List.zipWith (·+·) xs ys) (c*v) p) e ∧
      e.stacks 24 = [] ∧ e.stacks 35 = [] := by
  obtain ⟨t,e,he,ht,hready,h24,h35⟩ := MeasuredPairInsertion.command_eval H W C D L K N
    xs ys c v p d hd hl hr hlen hw hx hy hc hv hz hp hL hk hN
  have h := ht.trans ((pair_allowance_le H W C D L K N M hHM hWM hCM hDM hLM hKM hNM).trans
    (pair_to_common M X hX))
  refine ⟨t,e,.block he ?_,hready,h24,h35⟩
  change t ≤ 3000*X^5+1
  omega

#print axioms pair_allowance_le
#print axioms pair_to_common
#print axioms pair_block
end GIR.Complexity.CoarseSimulation
