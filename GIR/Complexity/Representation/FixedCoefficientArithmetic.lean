import GIR.Complexity.Representation.FixedCoefficientTape

/-! Arithmetic contract for a fixed-width coefficient cell. The unsigned
services may return any word of the reserved width with the required value;
the shared binary codec identifies it with the canonical cell. -/
namespace GIR.Complexity.FixedCoefficientArithmetic
open FixedCoefficientTape GIR.Algebra.OwnershipQuotient

def signed (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else m

/-- The branch contract of the physical unsigned add/subtract services. -/
def sumMagnitude (sx sy : Bool) (x y : Nat) : Nat :=
  if sx = sy then x+y else if x < y then y-x else x-y

def sumSign (sx sy : Bool) (x y : Nat) : Bool :=
  if sumMagnitude sx sy x y = 0 then false
  else if sx = sy then sx else if x < y then sy else sx

theorem sum_spec (sx sy : Bool) (x y : Nat) :
    signed (sumSign sx sy x y) (sumMagnitude sx sy x y) = signed sx x + signed sy y := by
  cases sx <;> cases sy <;> simp [signed, sumSign, sumMagnitude] <;> split <;> (try split) <;> (try simp_all) <;> omega

theorem sumMagnitude_eq (sx sy : Bool) (x y : Nat) :
    sumMagnitude sx sy x y = (signed sx x + signed sy y).natAbs := by
  rw [← sum_spec]
  unfold signed
  split <;> simp

theorem sumSign_eq (sx sy : Bool) (x y : Nat) :
    sumSign sx sy x y = decide (signed sx x + signed sy y < 0) := by
  rw [← sum_spec]
  unfold signed
  cases h : sumSign sx sy x y
  · simp
  · have hn : sumMagnitude sx sy x y ≠ 0 := by
      intro hz
      simp [sumSign,hz] at h
    simp [show 0 < sumMagnitude sx sy x y by omega]

theorem encode_decodeCoord (xs : List Bool) : encodeCoord xs.length (decodeCoord xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · change ((0 + 2*decodeCoord xs) % 2 == 1) :: encodeCoord xs.length ((0+2*decodeCoord xs)/2) = false::xs
      rw [show (0+2*decodeCoord xs)%2 = 0 by omega, show (0+2*decodeCoord xs)/2 = decodeCoord xs by omega, ih]
      rfl
    · change ((1 + 2*decodeCoord xs) % 2 == 1) :: encodeCoord xs.length ((1+2*decodeCoord xs)/2) = true::xs
      rw [show (1+2*decodeCoord xs)%2 = 1 by omega, show (1+2*decodeCoord xs)/2 = decodeCoord xs by omega, ih]
      rfl


/-- The already-qualified scatter reservation guarantees space for the
old coefficient, the contribution, and the new coefficient. -/
theorem scatterOperands_fit (xs : Array Int) (i w : Nat) (z : Int)
    (hi : i < xs.size) (h : arrayMass xs + z.natAbs < 2^w) :
    (arrayRead xs i).natAbs < 2^w ∧ z.natAbs < 2^w ∧
      (arrayRead xs i + z).natAbs < 2^w := by
  have ha := arrayMass_cell_le xs i hi
  have hb := Int.natAbs_add_le (arrayRead xs i) z
  omega

/-- No truncation of the signed result: the same width remains valid after
one measured update, including cancellation. -/
theorem scatterResult_fit (xs : Array Int) (i w : Nat) (z : Int)
    (hi : i < xs.size) (h : arrayMass xs + z.natAbs < 2^w) :
    decodeCell (encodeCell w (arrayRead xs i + z)) = arrayRead xs i + z :=
  decodeCell_encode _ _ (scatterOperands_fit xs i w z hi h).2.2

#print axioms encode_decodeCoord
#print axioms sum_spec
#print axioms sumMagnitude_eq
#print axioms sumSign_eq
#print axioms scatterOperands_fit
#print axioms scatterResult_fit

example : sumMagnitude true false 7 7 = 0 ∧ sumSign true false 7 7 = false := by decide
example : sumMagnitude false true 3 7 = 4 ∧ sumSign false true 3 7 = true := by decide
example : sumMagnitude true true 3 7 = 10 ∧ sumSign true true 3 7 = true := by decide
end GIR.Complexity.FixedCoefficientArithmetic
