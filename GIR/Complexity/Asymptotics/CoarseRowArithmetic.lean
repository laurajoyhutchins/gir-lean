import GIR.Complexity.Asymptotics.CoarseSimulationArithmetic

namespace GIR.Complexity.CoarseSimulation

/-- The row allowance includes replay of the right archive, parsing,
left-operand replay and the existing measured pair operation. -/
theorem row_budget_arithmetic (M A R P : Nat)
    (hA : A ≤ M) (hR : R ≤ M) (hP : P ≤ 10000*(M+1)^3) :
    8+7*(1+(2*M+2)*R)+(6*M+(7*A+8+P)+7)*R ≤ 20000*(M+1)^4 := by
  exact Nat.le_trans (row_polynomial M A R P 10000 3 hA hR (by decide) hP)
    (Nat.mul_le_mul_right _ (by decide : 10000+64 ≤ 20000))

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
