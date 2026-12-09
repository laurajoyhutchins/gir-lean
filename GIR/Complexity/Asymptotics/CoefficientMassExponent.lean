import GIR.Complexity.Representation.NestedCoefficientMassBounds

/-! Binary exponent of the physical contraction envelope used by
AccumulatorMagnitude. The bound is deliberately conservative and valid
also for empty incidence/predicate lists and zero colors. -/
namespace GIR.Complexity

theorem one_add_pow_two_le (b : Nat) : 1 + 2^b ≤ 2^(b+1) := by
  have hp := Nat.two_pow_pos b
  rw [Nat.pow_succ]
  omega

/-- Every factor in the existing contraction mass budget is accounted for.
In particular the number of colors multiplies the whole exponent. -/
theorem contraction_mass_exponent (N E R G b L : Nat) (hL : L ≤ 2^b) :
    (2^N * (1+(1+L)^E)^(R+E))^G ≤
      2^(G*(N+(1+(b+1)*E)*(R+E))) := by
  have h₁ : 1+L ≤ 2^(b+1) :=
    Nat.le_trans (Nat.add_le_add_left hL 1) (one_add_pow_two_le b)
  have h₂ : (1+L)^E ≤ 2^((b+1)*E) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left h₁ E
  have h₃ : 1+(1+L)^E ≤ 2^(1+(b+1)*E) := by
    simpa only [Nat.add_comm ((b+1)*E) 1] using
      Nat.le_trans (Nat.add_le_add_left h₂ 1) (one_add_pow_two_le ((b+1)*E))
  have h₄ : (1+(1+L)^E)^(R+E) ≤ 2^((1+(b+1)*E)*(R+E)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left h₃ _
  have h₅ : 2^N * (1+(1+L)^E)^(R+E) ≤ 2^(N+(1+(b+1)*E)*(R+E)) := by
    calc
      _ ≤ 2^N * 2^((1+(b+1)*E)*(R+E)) := Nat.mul_le_mul_left _ h₄
      _ = _ := (Nat.pow_add _ _ _).symm
  rw [Nat.mul_comm G, Nat.pow_mul]
  exact Nat.pow_le_pow_left h₅ G

example : (2^0 * (1+(1+1)^0)^(0+0))^0 ≤ 2^(0*(0+(1+(0+1)*0)*(0+0))) := by decide
example : (2^2 * (1+(1+2)^2)^(1+2))^2 ≤ 2^(2*(2+(1+(1+1)*2)*(1+2))) := by decide

#print axioms one_add_pow_two_le
#print axioms contraction_mass_exponent
end GIR.Complexity
