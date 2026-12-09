import Lean

namespace GIR.Complexity.CoarseSimulation

/-- Uniform polynomial allowance for each measured macro invocation.
The extra one pays for guards even if the local allowance vanishes. -/
def localAllowance (C d X : Nat) : Nat := C*X^d+1

/-- A bound on the complete macro execution, including final halt.
All variables are resource counts, not the magnitudes of integer data. -/
theorem macro_cost_le (C d X V : Nat) (hX : 1 ≤ X) :
    V*localAllowance C d X+1 ≤ (C+2)*(X+V)^(d+1) := by
  let Z := X+V
  have hz : 0 < Z := by dsimp [Z]; omega
  have hxz : X ≤ Z := by dsimp [Z]; omega
  have hvz : V ≤ Z := by dsimp [Z]; omega
  have hp : 1 ≤ Z^d := Nat.one_le_pow _ _ hz
  have hlocal : localAllowance C d X ≤ (C+1)*Z^d := by
    unfold localAllowance
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hxz d)) hp
  have hprod : V*localAllowance C d X ≤ (C+1)*Z^(d+1) := by
    calc
      _ ≤ Z*((C+1)*Z^d) := Nat.mul_le_mul hvz hlocal
      _ = (C+1)*Z^(d+1) := by rw [Nat.pow_succ]; ac_rfl
  have h1 : 1 ≤ Z^(d+1) := Nat.one_le_pow _ _ hz
  change V*localAllowance C d X+1 ≤ (C+2)*Z^(d+1)
  rw [Nat.add_mul]
  have h2 : 1 ≤ 2*Z^(d+1) := by omega
  have hh := Nat.add_le_add hprod h1
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

/-- Fixed polynomial overhead preserves a common exponential majorant. -/
theorem polynomial_lift (K R A X p h d : Nat)
    (hr : R ≤ A*X^p*2^h) :
    K*R^d ≤ (K*A^d)*X^(p*d)*2^(h*d) := by
  calc
    _ ≤ K*(A*X^p*2^h)^d := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hr d)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]; ac_rfl

#print axioms macro_cost_le
#print axioms polynomial_lift
end GIR.Complexity.CoarseSimulation
