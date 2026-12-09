import Lean

/-! Arithmetic for composing a common terminal envelope and a fixed-degree
machine overhead, without geographic terms or Mathlib tactics. -/
namespace GIR.Complexity.Mathematical.UniformResourceArithmetic

 theorem combine (A B X E J : Nat) (hX : 1 ≤ X) :
    A*X^390*2^E+B*X^75*2^J+1 ≤ (A+B+1)*X^390*2^(E+J) := by
  have he : 2^E ≤ 2^(E+J) := Nat.pow_le_pow_right (by decide) (by omega)
  have hj : 2^J ≤ 2^(E+J) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : X^75 ≤ X^390 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpos : 1 ≤ X^390*2^(E+J) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  calc
    _ ≤ A*X^390*2^(E+J)+B*X^390*2^(E+J)+X^390*2^(E+J) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ he)
        (Nat.mul_le_mul (Nat.mul_le_mul_left B hx) hj)) hpos
    _ = _ := by simp only [Nat.add_mul, Nat.one_mul]

 theorem fixedPower (A X H p K : Nat) :
    K*(A*X^390*2^H)^p = (K*A^p)*X^(390*p)*2^(p*H) := by
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm H p]
  ac_rfl

 theorem traversalProduct (A B X E J d : Nat) (hX : 1 ≤ X) :
    (B*X^6*2^J)*(1+A*X^d*2^E) ≤
      B*(A+1)*X^(6+d)*2^(J+E) := by
  have hpos : 1 ≤ X^d*2^E := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  have h : 1+A*X^d*2^E ≤ (A+1)*X^d*2^E := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ (B*X^6*2^J)*((A+1)*X^d*2^E) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl

#print axioms combine
#print axioms fixedPower
#print axioms traversalProduct
end GIR.Complexity.Mathematical.UniformResourceArithmetic
