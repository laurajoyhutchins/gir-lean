import GIR.Complexity.Parameters.UniformParameters

/-! The shared numerical terminal-size envelope. This theorem depends only
on the parameter schedule, not a reference counter or a resource receipt.
The declaration retains its existing name so theorem consumers are unchanged. -/
namespace GIR.Complexity.Mathematical.UniformCount

/-- A finite polynomial bound on the physical numeric dimensions of
every terminal admitted under the coupled schedule. -/
theorem terminal_dimension_polynomial (C n N m : Nat)
    (hN : N ≤ C*(scheduleScale n)^4*n) (hm : m ≤ 2*N+1) :
    N+m+scheduleWidth n+scheduleRate n+2 ≤ (3*C+5124)*(n+3)^15 := by
  let X := n+3
  let s := scheduleScale n
  have hx : 0 < X := by dsimp [X]; omega
  have hs : s ≤ X := by
    have h := (Nat.log2_le_self ((n+2).log2)).trans (Nat.log2_le_self (n+2))
    unfold s scheduleScale X
    exact max_le (by omega) (by omega)
  have hn : n ≤ X := by dsimp [X]; omega
  have hN' : N ≤ C*X^15 := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ C*X^4*X := Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 4)) hn
      _ = C*X^5 := by rw [show X^5 = X^4*X by rfl,Nat.mul_assoc]
      _ ≤ C*X^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
  have hk : scheduleWidth n ≤ 5120*X^15 :=
    (scheduleWidth_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 15))
  have hr : scheduleRate n ≤ X^15 := by
    change s^5 ≤ X^15
    exact (Nat.pow_le_pow_left hs 5).trans (Nat.pow_le_pow_right hx (by decide))
  have hpos : 1 ≤ X^15 := Nat.one_le_pow _ _ hx
  have h3 : (3*C)*X^15 = 3*(C*X^15) := by rw [Nat.mul_assoc]
  change N+m+scheduleWidth n+scheduleRate n+2 ≤ (3*C+5124)*X^15
  rw [Nat.add_mul,h3]
  omega

#print axioms terminal_dimension_polynomial
end GIR.Complexity.Mathematical.UniformCount
