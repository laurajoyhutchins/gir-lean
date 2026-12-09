import Lean
namespace GIR.Complexity.CoarseSimulation

theorem product_arithmetic (M A P Q T : Nat)
    (ha : A ≤ M) (hp : P ≤ M) (hq : Q ≤ M)
    (ht : T ≤ 10000*(M+1)^3) :
    3+(6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤
      30000*(M+1)^5 := by
  let Z := M+1
  have hz : 0 < Z := by dsimp [Z]; omega
  have hM : M ≤ Z := by dsimp [Z]; omega
  have hA := Nat.le_trans ha hM
  have hP := Nat.le_trans hp hM
  have hQ := Nat.le_trans hq hM
  have hZ3 : Z ≤ Z^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz (by decide : 1 ≤ 3)
  have hZ4 : Z ≤ Z^4 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hz (by decide : 1 ≤ 4)
  have h13 : 1 ≤ Z^3 := Nat.one_le_pow _ _ hz
  have h14 : 1 ≤ Z^4 := Nat.one_le_pow _ _ hz
  have h15 : 1 ≤ Z^5 := Nat.one_le_pow _ _ hz
  have ha3 := Nat.le_trans hA hZ3
  have ha4 := Nat.le_trans hA hZ4
  change T ≤ 10000*Z^3 at ht
  have hpair : 20*A+(7*A+8+T)+21 ≤ 10056*Z^3 := by omega
  have hrow : (20*A+(7*A+8+T)+21)*Q ≤ 10056*Z^4 := by
    calc
      _ ≤ (10056*Z^3)*Z := Nat.mul_le_mul hpair hQ
      _ = _ := by rw [Nat.pow_succ Z 3,Nat.mul_assoc]
  have hrow' : 6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7 ≤ 10089*Z^4 := by omega
  have hprod : (6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤ 10089*Z^5 := by
    calc
      _ ≤ (10089*Z^4)*Z := Nat.mul_le_mul hrow' hP
      _ = _ := by rw [Nat.pow_succ Z 4,Nat.mul_assoc]
  change _ ≤ 30000*Z^5
  omega

#print axioms product_arithmetic
end GIR.Complexity.CoarseSimulation
