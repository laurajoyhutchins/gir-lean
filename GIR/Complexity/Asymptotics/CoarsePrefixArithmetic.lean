import Lean
namespace GIR.Complexity.CoarseSimulation

/-- Bound the full pair-resource dimension from a common bound on width,
coordinate bits, coefficient bits and support. The two encoded record
lengths are calculated, not supplied as extra assumptions. -/
theorem prefix_dimension_arithmetic (H u B N M : Nat)
    (hH : H ≤ M) (hu : u ≤ M) (hB : B ≤ M) (hN : N ≤ M) :
    H+u+B+(2*(B+1)+3+(2*(H+1)+2)*u)+(1+(2*(H+2)+2)*u)+N+2 ≤
      30*(M+1)^2 := by
  have hL : (2*(H+1)+2)*u ≤ (2*(M+1)+2)*M :=
    Nat.mul_le_mul (by omega) hu
  have hK : (2*(H+2)+2)*u ≤ (2*(M+2)+2)*M :=
    Nat.mul_le_mul (by omega) hu
  have he : (M+1)^2 = M*M+2*M+1 := by
    rw [Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  rw [he]
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_add] at hL hK ⊢
  omega

#print axioms prefix_dimension_arithmetic
end GIR.Complexity.CoarseSimulation
