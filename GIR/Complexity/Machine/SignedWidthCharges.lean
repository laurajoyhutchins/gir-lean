import GIR.Complexity.Machine.SignedRefinement

/-! Instantiate the recovered signed arithmetic charges on a binary
magnitude envelope. Input words must already be canonical; constructing,
normalizing or copying inputs is not part of these local charge bounds. -/
namespace GIR.Complexity

def SignedWithin (B : Nat) (x : SignedWord) : Prop :=
  normalizeSigned x = x ∧ x.value.natAbs < 2^B

theorem signedWithin_width {B : Nat} {x : SignedWord} (hx : SignedWithin B x) :
    x.magnitude.length ≤ B := by
  have h := normalizeSigned_width_of_bound x B hx.2
  rw [hx.1] at h
  exact h

theorem signedAddCharge_of_width (x y B cost : Nat) (hx : x ≤ B) (hy : y ≤ B)
    (h : cost ≤ 13*(max x y+1)) : cost ≤ 13*(B+1) :=
  Nat.le_trans h (Nat.mul_le_mul_left 13 (Nat.add_le_add_right (Nat.max_le.mpr ⟨hx,hy⟩) 1))

theorem signedMulCharge_of_width (x y B cost : Nat) (hx : x ≤ B) (hy : y ≤ B)
    (h : cost ≤ 40*(x+1)*(x+y+1)) : cost ≤ 40*(B+1)*(B+B+1) :=
  Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hx 1))
    (Nat.add_le_add_right (Nat.add_le_add hx hy) 1))

theorem signedAdd_charge_within (B : Nat) (x y : SignedWord)
    (hx : SignedWithin B x) (hy : SignedWithin B y) :
    (signedAddNormalized x y).value = x.value+y.value ∧
    signedAddCharge x y ≤ 13*(B+1) :=
  ⟨signedAddNormalized_value x y,
    signedAddCharge_of_width _ _ B _ (signedWithin_width hx) (signedWithin_width hy) (signedAddCharge_le x y)⟩

theorem signedMul_charge_within (B : Nat) (x y : SignedWord)
    (hx : SignedWithin B x) (hy : SignedWithin B y) :
    (signedMul x y).1.value = x.value*y.value ∧
    (signedMul x y).2 ≤ 40*(B+1)*(B+B+1) :=
  ⟨(signedMul_correct_and_cost x y).1,
    signedMulCharge_of_width _ _ B _ (signedWithin_width hx) (signedWithin_width hy)
      (signedMul_correct_and_cost x y).2⟩

/-- Canonical output is within the envelope if the result value fits.
This theorem concerns representation, not the cost of normalization. -/
theorem signed_normalized_output_within (B : Nat) (x : SignedWord)
    (h : x.value.natAbs < 2^B) : SignedWithin B (normalizeSigned x) :=
  ⟨normalizeSigned_idempotent x, by rw [normalizeSigned_value]; exact h⟩

#print axioms signedWithin_width
#print axioms signedAdd_charge_within
#print axioms signedMul_charge_within
#print axioms signed_normalized_output_within
end GIR.Complexity
