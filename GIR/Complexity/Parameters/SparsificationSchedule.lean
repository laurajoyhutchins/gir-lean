import GIR.Complexity.Asymptotics.UniformGrowth
import GIR.Complexity.Parameters.SparsificationThreshold
import Mathlib.Data.Nat.Log

/-! Explicit, uniform width-three branching threshold. The executable
uses the original ambient dimension, not a search for an accuracy budget. -/
namespace GIR.Complexity

theorem sparsificationThreshold_ge (n : Nat) : 16 ≤ sparsificationThreshold n := by
  have h := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (scheduleScale_ge n) 2)
  change 16 ≤ 256 * scheduleScale n ^ 2
  omega

/-- For width three the source depth constant is 4+12M and the right
branch constant is 16. The ceiling logarithm of 4CM fits 16s. -/
theorem sparsification_log_argument (n : Nat) :
    4*(4+12*sparsificationThreshold n)*sparsificationThreshold n ≤ 2^(16*scheduleScale n) := by
  let s := scheduleScale n
  let M := sparsificationThreshold n
  change 4*(4+12*M)*M ≤ 2^(16*s)
  have hs : 3 ≤ s := scheduleScale_ge n
  have hM : 1 ≤ M := (by decide : 1 ≤ 16).trans (sparsificationThreshold_ge n)
  have hsPow : s ≤ 2^s := Nat.le_of_lt Nat.lt_two_pow_self
  have hMPow : M ≤ 2^(8+2*s) := by
    calc
      M = 2^8*s^2 := rfl
      _ ≤ 2^8*(2^s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsPow 2)
      _ = 2^(8+2*s) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm s 2]
  have hDepth : 4+12*M ≤ 16*M := by omega
  calc
    4*(4+12*M)*M ≤ 4*(16*M)*M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hDepth)
    _ = 64*M^2 := by rw [Nat.pow_two]; ac_rfl
    _ ≤ 64*(2^(8+2*s))^2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hMPow 2)
    _ = 2^(22+4*s) := by
      change 2^6*(2^(8+2*s))^2 = _
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    _ ≤ 2^(16*s) := Nat.pow_le_pow_right (by decide) (by omega)

/-- The exact integer budget test, without a real logarithm or unbounded
parameter search in the executable. -/
theorem sparsification_dyadic_budget (n : Nat) :
    16*Nat.clog 2 (4*(4+12*sparsificationThreshold n)*sparsificationThreshold n)*scheduleScale n ≤ sparsificationThreshold n := by
  have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 (sparsification_log_argument n)
  calc
    _ ≤ 16*(16*scheduleScale n)*scheduleScale n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
    _ = sparsificationThreshold n := by
      change 16 * (16 * scheduleScale n) * scheduleScale n = 256 * scheduleScale n ^ 2
      rw [Nat.pow_two]
      ring

/-- Exact dyadic numerator for the already selected branching threshold.
This is proof-side accounting, not a new threshold selector. -/
abbrev sparseVisitNumeratorAt (s : Nat) : Nat :=
  16*Nat.clog 2 (4*(4+12*sparsificationThresholdAt s)*sparsificationThresholdAt s)

def sparseVisitNumerator (n : Nat) : Nat := sparseVisitNumeratorAt (scheduleScale n)

/-- Round the sharper per-variable visit rate upward once, in the original
ambient dimension. -/
abbrev sparseVisitExponentAt (n s : Nat) : Nat :=
  n*sparseVisitNumeratorAt s/sparsificationThresholdAt s+1

def sparseVisitExponent (n : Nat) : Nat := sparseVisitExponentAt n (scheduleScale n)

theorem sparseVisitExponent_le (n : Nat) :
    sparseVisitExponent n ≤ n/scheduleScale n+1 := by
  let A := sparseVisitNumerator n
  let M := sparsificationThreshold n
  let s := scheduleScale n
  have hM : 0 < M := by have := sparsificationThreshold_ge n; omega
  have hs : 0 < s := by have := scheduleScale_ge n; omega
  have hb : A*s ≤ M := sparsification_dyadic_budget n
  have hdiv : (n*A/M)*M ≤ n*A := Nat.div_mul_le_self _ _
  have hm : ((n*A/M)*s)*M ≤ n*M := by
    calc
      _ = ((n*A/M)*M)*s := by ac_rfl
      _ ≤ (n*A)*s := Nat.mul_le_mul_right s hdiv
      _ = n*(A*s) := by ac_rfl
      _ ≤ n*M := Nat.mul_le_mul_left n hb
  have h := Nat.le_of_mul_le_mul_right hm hM
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le hs).2 h) 1

theorem sparseVisitExponent_sublinear : SublinearExponent sparseVisitExponent :=
  sublinearExponent_mono sparseVisitExponent_le sparsificationExponent_sublinear

#print axioms sparseVisitExponent_le
#print axioms sparseVisitExponent_sublinear
#print axioms sparsificationThreshold_ge
#print axioms sparsification_log_argument
#print axioms sparsification_dyadic_budget
end GIR.Complexity
