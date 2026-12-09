import GIR.Complexity.Machine.BinomialStepBoundary

namespace GIR.Complexity.BinomialStepBoundary

/-- Two linear normalizations and two clear/copy/clear replacements.
The old retained words have width W, the quotient at most 2W+1,
the raw sum at most 3W+2 and both normalized words at most W. -/
def resetBudget (c a q s c' a' : Nat) : Nat :=
  (17*q+29)+(17*s+29)+(2*c+9*c'+11)+(2*a+9*a'+11)

theorem resetBudget_bound (W c a q s c' a' : Nat)
    (hc : c ≤ W) (ha : a ≤ W) (hq : q ≤ 2*W+1)
    (hs : s ≤ 3*W+2) (hc' : c' ≤ W) (ha' : a' ≤ W) :
    resetBudget c a q s c' a' ≤ 107*W+131 := by
  unfold resetBudget
  omega

/-- The normalization/reset work does not change the quadratic order of
one arithmetic step. Counter management and input setup are separate. -/
theorem step_reset_bound (W : Nat) :
    stepBound W+(107*W+131) ≤ 2300*(W+1)^2 := by
  have h := stepBound_quadratic W
  have hx : W+1 ≤ (W+1)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hy : 1 ≤ (W+1)^2 := Nat.pow_pos (by omega)
  omega

#print axioms resetBudget_bound
#print axioms step_reset_bound
end GIR.Complexity.BinomialStepBoundary
