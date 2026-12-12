import GIR.Complexity.Enumeration.EnumerationAccounting
import GIR.RobustRetrieval.Binomial
import OAI.Algorithms.SubexponentialSAT.BranchTree

/-! Identify the actual bounded-mask visitor with the original compact
binomial infrastructure, then reuse the vendored analytic estimate.
No enumeration of rejected high-weight masks is required. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval
open scoped BigOperators

theorem maskLeafCount_binomSum (n cap : Nat) :
    maskLeafCount n cap = binomSum n cap := by
  induction n generalizing cap with
  | zero =>
    induction cap with
    | zero => rfl
    | succ cap ih => simpa [maskLeafCount, binomSum, binom] using ih
  | succ n ih =>
    cases cap with
    | zero => simp [maskLeafCount, ih, binomSum_zero]
    | succ cap =>
      simp [maskLeafCount, ih, binomSum_succ_succ]

theorem binom_eq_choose (n j : Nat) : binom n j = n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [binom]
  | succ n ih =>
    cases j with
    | zero => simp [binom]
    | succ j => rw [binom, Nat.choose_succ_succ, ih, ih]

theorem binomSum_eq_sum_choose (n cap : Nat) :
    binomSum n cap = ∑ j ∈ Finset.range (cap+1), n.choose j := by
  induction cap with
  | zero => simp [binomSum_zero]
  | succ cap ih =>
    rw [binomSum, Finset.sum_range_succ, ← ih, binom_eq_choose]

/-- Exact callback count, including cap greater than the mask width. -/
theorem foldMasks_count_choose (n cap : Nat) (prefixRev : Mask) (z : Nat) :
    foldMasks (fun _ a => a+1) n cap prefixRev z =
      z + ∑ j ∈ Finset.range (cap+1), n.choose j := by
  rw [foldMasks_count, maskLeafCount_binomSum, binomSum_eq_sum_choose]

/-- The finite count can use any positive real upper cutoff. The coupled
schedule will instantiate q with the real incidence bound divided by r. -/
theorem maskLeafCount_rpow_le (n cap : Nat) {q : ℝ}
    (hq : 0 < q) (hn : q ≤ n) (hc : (cap : ℝ) ≤ q) :
    (maskLeafCount n cap : ℝ) ≤ ((cap : ℝ)+1)*(4*(n : ℝ)/q)^q := by
  rw [maskLeafCount_binomSum, binomSum_eq_sum_choose]
  push_cast
  calc
    (∑ j ∈ Finset.range (cap+1), (n.choose j : ℝ)) ≤
        ∑ _j ∈ Finset.range (cap+1), (4*(n : ℝ)/q)^q := by
      apply Finset.sum_le_sum
      intro j hj
      apply OAI.Algorithms.SubexponentialSAT.BranchTree.choose_le_rpow_real n j hq hn
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hc
    _ = _ := by simp

theorem maskNodeCount_rpow_le (n cap : Nat) {q : ℝ}
    (hq : 0 < q) (hn : q ≤ n) (hc : (cap : ℝ) ≤ q) :
    (maskNodeCount n cap : ℝ) ≤
      ((n : ℝ)+1)*(((cap : ℝ)+1)*(4*(n : ℝ)/q)^q) := by
  have h : (maskNodeCount n cap : ℝ) ≤ ((n : ℝ)+1)*(maskLeafCount n cap : ℝ) := by
    exact_mod_cast maskNodeCount_le n cap
  exact h.trans (mul_le_mul_of_nonneg_left (maskLeafCount_rpow_le n cap hq hn hc) (by positivity))

example : maskLeafCount 5 2 = binomSum 5 2 := by decide
example : maskLeafCount 3 8 = 8 := by decide

#print axioms maskLeafCount_binomSum
#print axioms binom_eq_choose
#print axioms binomSum_eq_sum_choose
#print axioms foldMasks_count_choose
#print axioms maskLeafCount_rpow_le
#print axioms maskNodeCount_rpow_le
end GIR.Complexity
