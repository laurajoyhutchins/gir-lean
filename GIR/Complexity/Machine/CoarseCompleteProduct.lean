import GIR.Complexity.Machine.MeasuredPolynomialProduct
import GIR.Complexity.Machine.CoarsePairSimulation
import GIR.Complexity.Asymptotics.CoarsePrefixArithmetic
import GIR.Complexity.Asymptotics.CoarseProductArithmetic
import GIR.Algebra.PolynomialSupport
import Mathlib.Tactic.Ring

/-! Coarse bound on the actual complete serialized sparse multiplication
command. Both operands are physically present at its input boundary.
Preparing them, moving between factor products, and producing the
geographic batch stream are distinct machine operations. -/
namespace GIR.Complexity.CoarseSimulation
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls ProgramEncoding BatchVolumeArithmetic
open MeasuredPolynomialFold (encodeTerm)

def productResourceAllowance (M : Nat) : Nat := 30000*(30*(M+1)^2+1)^5

theorem complete_product_allowance (W D E B P Q M : Nat)
    (hw : W ≤ M) (hh : upperExponent (D+E) ≤ M) (hb : B ≤ M)
    (hs : (D+E+1)^W ≤ M)
    (hp : P ≤ (D+E+1)^W) (hq : Q ≤ (D+E+1)^W) :
    MeasuredPolynomialProduct.productAllowance (upperExponent (D+E)) W B D E B P Q ≤
      productResourceAllowance M := by
  let H := upperExponent (D+E)
  let A := TermProductPreparation.inputWidth H W B
  let L := termPayload W (H+1) (B+1)
  let K := 1+(2*(H+2)+2)*W
  let N := (D+E+1)^W
  let X := 30*(M+1)^2
  have hd := prefix_dimension_arithmetic H W B N M hh hw hb hs
  change H+W+B+A+K+N+2 ≤ X at hd
  have hL : L = A := by
    unfold L A termPayload coordinateFrame TermProductPreparation.inputWidth
    ring
  have ht := pair_allowance_le H W B B L K N X
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let T := MeasuredPairInsertion.allowance H W B B L K N
  change T ≤ 10000*(X+1)^3 at ht
  change 3+(6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤
    30000*(X+1)^5
  exact product_arithmetic X A P Q T (by omega) (by omega) (by omega) ht

/-- Use the actual command, with the true serialized input/output states.
The local polynomial allowance follows from four independent numerical
dimensions and separate operand/product mass bounds. -/
theorem complete_product_block (W D E B M : Nat) (p q : Poly)
    (base : PairReplay.Data) (hbase : MeasuredPolynomialProduct.ready q base [])
    (hp : KeysWithin (BoundedKey W D) p) (hnp : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W E) q) (hnq : (keys q).Nodup)
    (hmp : coefficientMass p ≤ 2^B) (hmq : coefficientMass q ≤ 2^B)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hw : W ≤ M) (hh : upperExponent (D+E) ≤ M) (hb : B ≤ M)
    (hs : (D+E+1)^W ≤ M) (v pr f : Bool) :
    ∃ t next, MacroCmd.Run (productResourceAllowance M)
      (.block MeasuredPolynomialProduct.command) 1 t
        (RecordPrograms.state PairReplay.outer base v pr f (encodeRecords (p.map encodeTerm)) [])
        (RecordPrograms.state PairReplay.outer next false true false [] []) ∧
      MeasuredPolynomialProduct.ready q next (mul p q) ∧
      (RecordPrograms.state PairReplay.outer next false true false [] []).stacks 0 =
        encodeRecords (InsertionRecordIterator.records (mul p q)) := by
  let H := upperExponent (D+E)
  have hi : ∀ t ∈ p++q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^B := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have hk := hp t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact ⟨hk.1,fun x hx => (hk.2 x hx).trans
        ((Nat.le_add_right D E).trans (le_two_pow_upperExponent (D+E))),
        (storedCoefficient_le_mass p t.1 t.2 ht).trans hmp⟩
    · have hk := hq t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact ⟨hk.1,fun x hx => (hk.2 x hx).trans
        ((Nat.le_add_left E D).trans (le_two_pow_upperExponent (D+E))),
        (storedCoefficient_le_mass q t.1 t.2 ht).trans hmq⟩
  have hP : p.length ≤ (D+E+1)^W :=
    (bounded_support_length_le W D p hnp hp).trans
      (Nat.pow_le_pow_left (by omega) W)
  have hQ : q.length ≤ (D+E+1)^W :=
    (bounded_support_length_le W E q hnq hq).trans
      (Nat.pow_le_pow_left (by omega) W)
  obtain ⟨t,next,ht,hr,he,hout⟩ :=
    MeasuredPolynomialProduct.command_eval H W B D E B p q base hbase hp hq hm hi v pr f
  exact ⟨t,next,.block he (ht.trans (complete_product_allowance W D E B _ _ M
    hw hh hb hs hP hQ)),hr,hout⟩

/-- Fixed tenth-degree overhead in the independent resource dimension. -/
theorem productResourceAllowance_polynomial (M : Nat) :
    productResourceAllowance M ≤ (30000*31^5)*(M+1)^10 := by
  let Z := M+1
  have hz : 1 ≤ Z^2 := Nat.one_le_pow _ _ (by dsimp [Z]; omega)
  have h : 30*Z^2+1 ≤ 31*Z^2 := by omega
  change 30000*(30*Z^2+1)^5 ≤ _
  calc
    _ ≤ 30000*(31*Z^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]

#print axioms complete_product_allowance
#print axioms complete_product_block
#print axioms productResourceAllowance_polynomial
end GIR.Complexity.CoarseSimulation
