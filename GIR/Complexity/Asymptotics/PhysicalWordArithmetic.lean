import Lean
namespace GIR.Complexity.PhysicalWordArithmetic

theorem formula_three_le (n : Nat) :
    n + 2 + (4 + (8*n+8)*3) * (4*(2*n+1)^3) ≤ 1000*(n+3)^4 := by
  let X := n+3
  have hx : 0 < X := by dsimp [X]; omega
  have h1 : n+2 ≤ X := by dsimp [X]; omega
  have h2 : 4+(8*n+8)*3 ≤ 28*X := by dsimp [X]; omega
  have h3 : 2*n+1 ≤ 2*X := by dsimp [X]; omega
  have h4 : 4*(2*n+1)^3 ≤ 32*X^3 := by
    calc
      _ ≤ 4*(2*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 3)
      _ = _ := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have h5 := Nat.mul_le_mul h2 h4
  have h6 : (28*X)*(32*X^3) = 896*X^4 := by
    rw [show X^4 = X * X^3 by exact Nat.pow_succ']
    rw [show (896:Nat) = 28*32 by decide]
    ac_rfl
  rw [h6] at h5
  have h7 : X ≤ X^4 := by simpa using Nat.pow_le_pow_right hx (by decide : 1 ≤ 4)
  change n+2+(4+(8*n+8)*3)*(4*(2*n+1)^3) ≤ 1000*X^4
  omega

#print axioms formula_three_le
end GIR.Complexity.PhysicalWordArithmetic
