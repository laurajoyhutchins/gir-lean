import Lean

/-! A common polynomial for the currently exposed physical service
allowances. This is scalar arithmetic over the published component
bounds, not a claim that every remaining service has been implemented.
In particular A bounds live word lengths, not final output size alone. -/
namespace GIR.Complexity.Mathematical.PhysicalServiceArithmetic

def foldCoefficient : Nat := 17025+30000*31^5
def signedCoefficient : Nat := 8000+11000*31^4

/-- The charge for a conservative fixed collection of component calls
within one stage. No factor of R for traversal multiplicity is hidden
here; that is accounted for by NestedExecutionArithmetic. -/
def allowance (R : Nat) : Nat :=
  let A := 1000*(R+3)^5
  foldCoefficient*(R+3)^11 +
  6*A+8+signedCoefficient*(R+3)^8 +
  (104*A+165) + (49*R+70) +
  16*(9*A+8) + 16*(8*A+11) +
  16*(10*A+3) +
  2700*(R+2)^3+9*R+8*A+24 +
  20*A+10*(R+1)+16

def coefficient : Nat :=
  (foldCoefficient+signedCoefficient+1000000)*4^11

theorem allowance_le (R : Nat) (hR : 1 ≤ R) :
    allowance R ≤ coefficient*R^11 := by
  let X := R+3
  let A := 1000*X^5
  have hx : 0 < X := by dsimp [X]; omega
  have h1 : 1 ≤ X^11 := Nat.one_le_pow _ _ hx
  have h5 : X^5 ≤ X^11 := Nat.pow_le_pow_right hx (by decide)
  have h8 : X^8 ≤ X^11 := Nat.pow_le_pow_right hx (by decide)
  have h3 : (R+2)^3 ≤ X^11 :=
    Nat.le_trans (Nat.pow_le_pow_left (show R+2 ≤ X by dsimp [X]; omega) 3)
      (Nat.pow_le_pow_right hx (by decide))
  have hR' : R ≤ X^11 := by
    have h : X ≤ X^11 := by
      simpa only [Nat.pow_one] using
        (Nat.pow_le_pow_right hx (show 1 ≤ 11 by decide))
    exact Nat.le_trans (show R ≤ X by dsimp [X]; omega) h
  have ha : A ≤ 1000*X^11 := Nat.mul_le_mul_left 1000 h5
  have hs := Nat.mul_le_mul_left signedCoefficient h8
  have hm : allowance R ≤
      (foldCoefficient+signedCoefficient+1000000)*X^11 := by
    change foldCoefficient*X^11+6*A+8+signedCoefficient*X^8+
      (104*A+165)+(49*R+70)+16*(9*A+8)+16*(8*A+11)+
      16*(10*A+3)+2700*(R+2)^3+9*R+8*A+24+
      20*A+10*(R+1)+16 ≤ _
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hX : X ≤ 4*R := by dsimp [X]; omega
  calc
    _ ≤ (foldCoefficient+signedCoefficient+1000000)*X^11 := hm
    _ ≤ (foldCoefficient+signedCoefficient+1000000)*(4*R)^11 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 11)
    _ = coefficient*R^11 := by
      rw [Nat.mul_pow,← Nat.mul_assoc]
      rfl

theorem coefficient_pos : 1 ≤ coefficient := by decide

#print axioms allowance_le
#print axioms coefficient_pos
end GIR.Complexity.Mathematical.PhysicalServiceArithmetic
