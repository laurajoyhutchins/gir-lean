import Lean

namespace GIR.Complexity.CoarseSimulation

/-- The row allowance includes replay of the right archive, parsing,
left-operand replay and the existing measured pair operation. -/
theorem row_budget_arithmetic (M A R P : Nat)
    (hA : A ≤ M) (hR : R ≤ M) (hP : P ≤ 10000*(M+1)^3) :
    8+7*(1+(2*M+2)*R)+(6*M+(7*A+8+P)+7)*R ≤ 20000*(M+1)^4 := by
  let Z := M+1
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hm : M ≤ Z := by dsimp [Z]; omega
  have hr : R ≤ Z := Nat.le_trans hR hm
  have hz3 : Z ≤ Z^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 3)
  have hm3 := Nat.le_trans hm hz3
  have ha3 := Nat.le_trans hA hm3
  have h13 : 1 ≤ Z^3 := Nat.one_le_pow _ _ hZ
  have h12 : 1 ≤ Z^2 := Nat.one_le_pow _ _ hZ
  have h14 : 1 ≤ Z^4 := Nat.one_le_pow _ _ hZ
  have h24 : Z^2 ≤ Z^4 := Nat.pow_le_pow_right hZ (by decide)
  have harc : 1+(2*M+2)*R ≤ 3*Z^2 := by
    have h : (2*M+2)*R ≤ 2*Z^2 := by
      calc
        _ ≤ (2*Z)*Z := Nat.mul_le_mul (by dsimp [Z]; omega) hr
        _ = _ := by rw [Nat.pow_two,Nat.mul_assoc]
    omega
  have harc' := Nat.le_trans harc (Nat.mul_le_mul_left 3 h24)
  have hper : 6*M+(7*A+8+P)+7 ≤ 10028*Z^3 := by
    change P ≤ 10000*Z^3 at hP
    omega
  have hprod : (6*M+(7*A+8+P)+7)*R ≤ 10028*Z^4 := by
    calc
      _ ≤ (10028*Z^3)*Z := Nat.mul_le_mul hper hr
      _ = _ := by rw [Nat.pow_succ Z 3,Nat.mul_assoc]
  change 8+7*(1+(2*M+2)*R)+(6*M+(7*A+8+P)+7)*R ≤ 20000*Z^4
  omega

/-- A complete outer record iterator, conditional on a uniform fourth
power row allowance which includes all of its actual callback work. -/
theorem outer_budget_arithmetic (M R C : Nat) (hR : R ≤ M) :
    3+(6*M+C*(M+1)^4+7)*R ≤ (C+16)*(M+1)^5 := by
  let Z := M+1
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hm : M ≤ Z := by dsimp [Z]; omega
  have hr : R ≤ Z := Nat.le_trans hR hm
  have hm4 : M ≤ Z^4 := Nat.le_trans hm (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 4))
  have h14 : 1 ≤ Z^4 := Nat.one_le_pow _ _ hZ
  have h15 : 1 ≤ Z^5 := Nat.one_le_pow _ _ hZ
  have hper : 6*M+C*Z^4+7 ≤ (C+13)*Z^4 := by rw [Nat.add_mul]; omega
  have hprod : (6*M+C*Z^4+7)*R ≤ (C+13)*Z^5 := by
    calc
      _ ≤ ((C+13)*Z^4)*Z := Nat.mul_le_mul hper hr
      _ = _ := by rw [Nat.pow_succ Z 4,Nat.mul_assoc]
  change 3+(6*M+C*Z^4+7)*R ≤ (C+16)*Z^5
  rw [Nat.add_mul (C) 13] at hprod
  rw [Nat.add_mul C 16]
  omega

#print axioms row_budget_arithmetic
#print axioms outer_budget_arithmetic
end GIR.Complexity.CoarseSimulation
