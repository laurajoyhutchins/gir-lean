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

/-- The final physical magnitude word need not carry a second proof of
canonicality. Width and value determine it completely. -/
theorem finishCell_refines (w : Nat) (sx sy : Bool) (x y : Nat)
    (mag : List Bool) (hwidth : mag.length = w)
    (hvalue : decodeCoord mag = sumMagnitude sx sy x y) :
    (sumSign sx sy x y :: mag).reverse =
      (encodeCell w (signed sx x + signed sy y)).reverse := by
  rw [word_eq_of_width_value w mag _ hwidth hvalue]
  simp only [encodeCell, sumMagnitude_eq, sumSign_eq]

/-- The unsigned multiplication backend supplies only the magnitude.
Normalize the sign exactly once, including a zero product. -/
def productSign (sx sy : Bool) (m : Nat) : Bool := (m != 0) && (sx ^^ sy)

theorem productMagnitude_eq (sx sy : Bool) (x y : Nat) :
    (signed sx x * signed sy y).natAbs = x*y := by
  rw [Int.natAbs_mul]
  cases sx <;> cases sy <;> simp [signed]

theorem productSign_eq (sx sy : Bool) (x y : Nat) :
    productSign sx sy (x*y) = decide (signed sx x * signed sy y < 0) := by
  cases sx <;> cases sy <;> by_cases h : x*y = 0 <;>
    simp [productSign,signed,Int.mul_neg,Int.neg_mul,← Int.natCast_mul,Nat.pos_iff_ne_zero,h]

/-- Exact endpoint for a multiplication service after the existing
canonicalization and fixed-width padding operations. No independent
proof of the result's bit encoding is necessary. -/
theorem finishProduct_refines (w : Nat) (sx sy : Bool) (x y : Nat)
    (mag : List Bool) (hwidth : mag.length = w)
    (hvalue : decodeCoord mag = x*y) :
    productSign sx sy (x*y) :: mag = encodeCell w (signed sx x * signed sy y) := by
  rw [word_eq_of_width_value w mag _ hwidth hvalue]
  simp only [encodeCell, productMagnitude_eq, productSign_eq]

#print axioms productMagnitude_eq
#print axioms productSign_eq
#print axioms finishProduct_refines

#eval do
  let mut count := 0
  for w in List.range 5 do
    for x in List.range (2^w) do
      for y in List.range (2^w) do
        if x*y < 2^w then
          for sx in [false,true] do
            for sy in [false,true] do
              let mag := encodeCoord w (x*y)
              if productSign sx sy (x*y) :: mag != encodeCell w (signed sx x * signed sy y) then
                throw (IO.userError "signed product endpoint mismatch")
              count := count+1
  IO.println s!"{count} signed product endpoint fixtures passed"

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

/-- Specification of the physical signed arithmetic callback on two
encoded cells. No host operation in this definition is a machine step. -/
def sumCell (w : Nat) (left right : List Bool) : List Bool :=
  let sx := left.headD false
  let sy := right.headD false
  let x := decodeCoord left.tail
  let y := decodeCoord right.tail
  sumSign sx sy x y :: encodeCoord w (sumMagnitude sx sy x y)

theorem signed_encoded (z : Int) : signed (decide (z < 0)) z.natAbs = z := by
  unfold signed
  simp only [decide_eq_true_eq]
  split
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega
  · exact Int.ofNat_natAbs_of_nonneg (by omega)

theorem sumCell_encode (w : Nat) (x y : Int)
    (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    sumCell w (encodeCell w x) (encodeCell w y) = encodeCell w (x+y) := by
  simp only [sumCell,encodeCell,List.headD_cons,List.tail_cons,decode_encodeCoord _ _ hx,
    decode_encodeCoord _ _ hy,sumSign_eq,sumMagnitude_eq,signed_encoded]

/-- Source-level specification of the linked physical update. A discarded
product has no cell address and is a no-op. -/
def encodedScatter (w : Nat) (tape : List Bool) (target : Option Nat) (z : Int) : List Bool :=
  match target with
  | none => tape
  | some i => replaceBits w i tape (sumCell w (cellBits w i tape) (encodeCell w z))

/-- Exact replacement of a scatter update at the bit-tape boundary.
The remaining machine theorem must refine this actual operation. -/
theorem encodedScatter_refines (w : Nat) (xs : Array Int) (target : Option Nat) (z : Int)
    (h : arrayMass xs + z.natAbs < 2^w)
    (ht : ∀ i, target = some i → i < xs.size) :
    encodedScatter w (encodeTable w xs.toList) target z =
      encodeTable w (scatterStep xs target z).toList := by
  cases target with
  | none => rfl
  | some i =>
    have hi := ht i rfl
    have hfit := scatterOperands_fit xs i w z hi h
    have hlist : i < xs.toList.length := by simpa using hi
    have hval : xs.toList[i] = arrayRead xs i := by
      rw [Array.getElem_toList]
      simp [arrayRead, Array.getElem?_eq_getElem hi]
    have hc := cellBits_index w i xs.toList hlist
    rw [hval] at hc
    simp only [encodedScatter]
    rw [hc,sumCell_encode w _ _ hfit.1 hfit.2.1,scatter_write w i xs z hi]

#print axioms sumCell_encode
#print axioms encodedScatter_refines
#print axioms finishCell_refines
#print axioms sum_spec
#print axioms sumMagnitude_eq
#print axioms sumSign_eq
#print axioms scatterOperands_fit
#print axioms scatterResult_fit

example : sumMagnitude true false 7 7 = 0 ∧ sumSign true false 7 7 = false := by decide
example : sumMagnitude false true 3 7 = 4 ∧ sumSign false true 3 7 = true := by decide
example : sumMagnitude true true 3 7 = 10 ∧ sumSign true true 3 7 = true := by decide
end GIR.Complexity.FixedCoefficientArithmetic
