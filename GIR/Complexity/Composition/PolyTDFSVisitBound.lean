import GIR.Complexity.Composition.PolyTDFSDerivation
import GIR.Complexity.Parameters.SparsificationSchedule

/-! Instantiate the exact width-three path charge for the single executable
threshold. The source's accuracy-indexed threshold search is not executed. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.CNF (Formula)
set_option maxHeartbeats 1000000

@[simp] theorem width_three_depth (M : Nat) : SparseCharging.depthConstant 3 M = 4+12*M := by
  simp [SparseCharging.depthConstant,Finset.sum_range_succ]
  ring

@[simp] theorem width_three_right : SparseCharging.rightConstant 3 = 16 := by
  norm_num [SparseCharging.rightConstant,Finset.sum_range_succ]

theorem schedule_real_budget (n : Nat) :
    (16 : ℝ) / sparsificationThreshold n *
      Real.logb 2 (4 * ((4+12*sparsificationThreshold n : Nat) : ℝ) * sparsificationThreshold n) ≤
      1 / (scheduleScale n : ℝ) := by
  let M := sparsificationThreshold n
  let s := scheduleScale n
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by have := sparsificationThreshold_ge n; omega)
  have hsr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by have := scheduleScale_ge n; omega)
  have hceil : Real.logb 2 (4 * ((4+12*M : Nat) : ℝ) * M) ≤
      (Nat.clog 2 (4*(4+12*M)*M) : ℝ) := by
    have h := Nat.le_ceil (Real.logb (2 : ℕ) (4*(4+12*M)*M : ℕ))
    rw [Real.natCeil_logb_natCast 2 (4*(4+12*M)*M)] at h
    simpa using h
  have ht : (16 : ℝ) * Nat.clog 2 (4*(4+12*M)*M) * s ≤ M := by
    exact_mod_cast sparsification_dyadic_budget n
  change (16 : ℝ) / M * _ ≤ 1 / s
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hMr hsr).mpr
  simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by norm_num : (0:ℝ) ≤ 16)) hsr.le).trans ht

/-- Bound *all* visits of the concrete derivation, with exact integer
rounding and a fixed uniform threshold. -/
theorem ConcreteDerivation.scheduled_visit_bound {n : Nat} {f : Formula} {F : TFormula n} {t : BranchTree.Tree}
    (h : ConcreteDerivation (sparsificationThreshold n) f F t) :
    t.nodeCount ≤ ( (4+12*sparsificationThreshold n)*n+1)^2 * 2^(n/scheduleScale n+1) := by
  let M := sparsificationThreshold n
  let C := 4+12*M
  let s := scheduleScale n
  have hM : 16 ≤ M := sparsificationThreshold_ge n
  have hM' : 2 ≤ M := by omega
  have hv := h.normalized
  have hdepth : ∀ p ∈ t.paths, p.length ≤ C*n := by
    intro p hp
    obtain ⟨G,hG⟩ := h.selectedPaths p hp
    simpa [C] using hG.length_le hM' hv.antichain hv.not_tautological hv.width
  have hB : ∀ p ∈ t.paths, p.count true ≤ 16*n/M := by
    intro p hp
    obtain ⟨G,hG⟩ := h.selectedPaths p hp
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa using hG.count_true_mul_le hM' hv.antichain hv.not_tautological hv.width
  have hr := SparseBudget.nodeCount_le t C 16 n M (1/(s:ℝ)) (by dsimp [C]; omega) (by decide) hM
    (schedule_real_budget n) hdepth hB
  have hs : 0 < s := by have := scheduleScale_ge n; omega
  have hround : (n : ℝ) / s ≤ ((n/s+1 : Nat) : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hs : (0:ℝ) < s)).mpr
    exact_mod_cast (show n ≤ (n/s+1)*s by
      have hm := Nat.mod_lt n hs
      have hd := Nat.div_add_mod n s
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/s) s]
      omega)
  have hpow : (2 : ℝ)^(1/(s:ℝ)*(n:ℝ)) ≤ (2 : ℝ)^(n/s+1 : Nat) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using hround
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ((C*n+1:Nat):ℝ)^2))
  exact_mod_cast hr'

#print axioms schedule_real_budget
#print axioms ConcreteDerivation.scheduled_visit_bound
end GIR.Complexity.PolyTSparsificationSyntax
