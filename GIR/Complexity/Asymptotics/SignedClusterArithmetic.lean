import Lean

namespace GIR.Complexity.SignedClusterArithmetic

/-- Charged archive routing, unary unit construction and one measured row.
The archive bound A is independent of the individual term width L. -/
theorem step_arithmetic (X A W L Q T : Nat)
    (hw : W ≤ X) (hl : L ≤ X) (hq : Q ≤ X)
    (ht : T ≤ 10000*(X+1)^3) :
    8*A+9+(29*W+36+(15+(20*L+(7*L+8+T)+21)*Q+2*L+3)) ≤
      8*A+11000*(X+1)^4 := by
  let Z := X+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hX : X ≤ Z := by dsimp [Z]; omega
  have hW := Nat.le_trans hw hX
  have hL := Nat.le_trans hl hX
  have hQ := Nat.le_trans hq hX
  have hZ3 : Z ≤ Z^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz (by decide : 1 ≤ 3)
  have hZ4 : Z ≤ Z^4 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz (by decide : 1 ≤ 4)
  have h13 : 1 ≤ Z^3 := Nat.one_le_pow _ _ hz
  have h14 : 1 ≤ Z^4 := Nat.one_le_pow _ _ hz
  have hl3 := Nat.le_trans hL hZ3
  have hl4 := Nat.le_trans hL hZ4
  have hw4 := Nat.le_trans hW hZ4
  change T ≤ 10000*Z^3 at ht
  have hpair : 20*L+(7*L+8+T)+21 ≤ 10056*Z^3 := by omega
  have hrow : (20*L+(7*L+8+T)+21)*Q ≤ 10056*Z^4 := by
    calc
      _ ≤ (10056*Z^3)*Z := Nat.mul_le_mul hpair hQ
      _ = _ := by rw [Nat.pow_succ Z 3,Nat.mul_assoc]
  change _ ≤ 8*A+11000*Z^4
  omega

/-- A common resource M also controls archive lengths. No restriction on
cancellation or the signs of the polynomial coefficients is used. -/
theorem step_polynomial (M A : Nat) (ha : A ≤ 1000*(M+3)^5) :
    8*A+11000*(30*(M+1)^2+1)^4 ≤
      (8000+11000*31^4)*(M+3)^8 := by
  let Z := M+3
  have hz : 0 < Z := by dsimp [Z]; omega
  have h2 : 1 ≤ Z^2 := Nat.one_le_pow _ _ hz
  have hpow : (M+1)^2 ≤ Z^2 := Nat.pow_le_pow_left (by dsimp [Z]; omega) 2
  have hbase : 30*(M+1)^2+1 ≤ 31*Z^2 := by omega
  have h4 := Nat.pow_le_pow_left hbase 4
  rw [Nat.mul_pow,← Nat.pow_mul] at h4
  change (30*(M+1)^2+1)^4 ≤ 31^4*Z^8 at h4
  have h5 : Z^5 ≤ Z^8 := Nat.pow_le_pow_right hz (by decide)
  change A ≤ 1000*Z^5 at ha
  have ha' : A ≤ 1000*Z^8 := Nat.le_trans ha (Nat.mul_le_mul_left _ h5)
  change _ ≤ (8000+11000*31^4)*Z^8
  rw [Nat.add_mul,Nat.mul_assoc]
  have ht := Nat.mul_le_mul_left 11000 h4
  rw [← Nat.mul_assoc] at ht ⊢
  omega

#print axioms step_arithmetic
#print axioms step_polynomial
end GIR.Complexity.SignedClusterArithmetic
