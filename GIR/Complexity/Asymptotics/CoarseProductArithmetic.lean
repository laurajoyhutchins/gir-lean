import GIR.Complexity.Asymptotics.CoarseSimulationArithmetic
namespace GIR.Complexity.CoarseSimulation

theorem product_arithmetic (M A P Q T : Nat)
    (ha : A ≤ M) (hp : P ≤ M) (hq : Q ≤ M)
    (ht : T ≤ 10000*(M+1)^3) :
    3+(6*A+(15+(20*A+(7*A+8+T)+21)*Q+2*A+3)+7)*P ≤
      30000*(M+1)^5 := by
  exact Nat.le_trans (product_polynomial M A P Q T 10000 3 ha hp hq (by decide) ht)
    (Nat.mul_le_mul_right _ (by decide : 10000+92 ≤ 30000))

#print axioms product_arithmetic
end GIR.Complexity.CoarseSimulation
