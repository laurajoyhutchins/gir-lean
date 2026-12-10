import GIR.Complexity.Composition.UniformTerminalDensity
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseCharging
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Uniform visit-count arithmetic, independent of physical DFS commands.
The original declaration names and proof bodies are preserved. -/
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

namespace GIR.Complexity

theorem depthConstant_three (M : Nat) :
    SparseCharging.depthConstant 3 M = 4 + 12 * M := by
  simp [SparseCharging.depthConstant, Finset.sum_range_succ]
  <;> ring

theorem rightConstant_three : SparseCharging.rightConstant 3 = 16 := by
  norm_num [SparseCharging.rightConstant, Finset.sum_range_succ]

#print axioms depthConstant_three
#print axioms rightConstant_three

end GIR.Complexity

namespace GIR.Complexity.ScheduledDFS

/-- The sharp visit exponent rounded upward once is sublinear in the
original declared dimension, not the size of a reduced terminal. -/
theorem visitExponent_sublinear :
    SublinearExponent (fun n => n / scheduleScale n + 1) :=
  scheduled_sparse_rate_sublinear

/-- Integer upper bound for the actual reciprocal visit exponent. -/
theorem rounded_visit_bound (n visits : Nat)
    (h : (visits : ℝ) ≤
      ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
      (2 : ℝ)^((n : ℝ) / scheduleScale n)) :
    visits ≤ (SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 *
      2^(n / scheduleScale n + 1) := by
  let s := scheduleScale n
  have hs : 0 < s := by have := scheduleScale_ge n; omega
  have hr : n ≤ (n / s + 1) * s := by
    have hm := Nat.mod_lt n hs
    have he := Nat.mod_add_div n s
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / s) s]
    omega
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hcast : (n : ℝ) ≤ ((n / s + 1 : Nat) : ℝ) * (s : ℝ) := by
    exact_mod_cast hr
  have hdiv := (div_le_iff₀ hsr).2 hcast
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv
  rw [Real.rpow_natCast] at hp
  have hh := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact_mod_cast hh


/-- The prefactor in the sharp traversal estimate is a single fixed
polynomial in the original variable count. The constant comes from
the actual threshold selector, not a separately chosen threshold. -/
theorem visitPrefactor_polynomial :
    ∃ K : Nat, ∀ n,
      (SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 ≤
        K * (n+3)^6 := by
  obtain ⟨C,hC⟩ := scheduleThreshold_quadratic
  refine ⟨(5+12*C)^2, ?_⟩
  intro n
  let X := n+3
  have hx : 0 < X := by dsimp [X]; omega
  have hs : scheduleScale n ≤ X := by
    unfold scheduleScale
    have h := (Nat.log2_le_self ((n+2).log2)).trans (Nat.log2_le_self (n+2))
    exact max_le (by dsimp [X]; omega) (by dsimp [X]; omega)
  have hM := (hC n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 2))
  have hX2 : 1 ≤ X^2 := Nat.one_le_pow _ _ hx
  have hX3 : 1 ≤ X^3 := Nat.one_le_pow _ _ hx
  have hdepth : SparseCharging.depthConstant 3 (scheduleThreshold n) ≤
      (4+12*C)*X^2 := by
    rw [depthConstant_three, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 hX2)
      (Nat.mul_le_mul_left 12 hM)
  have hn : n ≤ X := by dsimp [X]; omega
  have hprod := Nat.mul_le_mul hdepth hn
  have hbase : SparseCharging.depthConstant 3 (scheduleThreshold n)*n+1 ≤
      (5+12*C)*X^3 := by
    calc
      _ ≤ ((4+12*C)*X^2)*X+1 := Nat.add_le_add_right hprod 1
      _ = (4+12*C)*X^3+1 := by ring
      _ ≤ _ := by
        rw [show (5+12*C)*X^3 = (4+12*C)*X^3+X^3 by ring]
        omega
  calc
    _ ≤ ((5+12*C)*X^3)^2 := Nat.pow_le_pow_left hbase 2
    _ = (5+12*C)^2*X^6 := by ring

/-- The measured transition history has an input-independent polynomial
prefactor and one common sublinear integer exponent. -/
theorem uniform_visit_envelope :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n visits : Nat,
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) →
      visits ≤ K*(n+3)^6*2^(H n) := by
  obtain ⟨K,hK⟩ := visitPrefactor_polynomial
  refine ⟨K,fun n => n/scheduleScale n+1,visitExponent_sublinear,?_⟩
  intro n visits h
  exact (rounded_visit_bound n visits h).trans
    (Nat.mul_le_mul_right _ (hK n))

#print axioms visitExponent_sublinear
#print axioms rounded_visit_bound
#print axioms visitPrefactor_polynomial
#print axioms uniform_visit_envelope

end GIR.Complexity.ScheduledDFS
