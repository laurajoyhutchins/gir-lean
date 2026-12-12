import GIR.Complexity.Composition.ExecutionInjection
import GIR.Complexity.Composition.PolyTDFSResources

/-! Estimate the ambient sparse address space itself. The proof uses
the source binomial estimate and the integer schedule's rate inequality,
not a bound on the number of executed visits. -/
namespace GIR.Complexity.ExecutionInjection
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open PolyTSparsificationSyntax PolyTDFS
open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000 in
def depthLimit (n : Nat) := (4+12*sparsificationThreshold n)*n
set_option maxHeartbeats 1000000 in
def rightLimit (n : Nat) := 16*n/sparsificationThreshold n

set_option maxHeartbeats 1000000 in
theorem scheduled_address_capacity (n : Nat) :
    (sparseCodes (depthLimit n) (rightLimit n)).card ≤
      (depthLimit n+1)^2 * 2^(n/scheduleScale n+1) := by
  let M := sparsificationThreshold n
  let C := 4+12*M
  let s := scheduleScale n
  let D := C*n
  let R := 16*n/M
  have hM : 16 ≤ M := sparsificationThreshold_ge n
  have hMr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hs : 0 < s := by have := scheduleScale_ge n; omega
  have hrD : R ≤ D := by
    have hr : R ≤ n := Nat.div_le_of_le_mul (by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_right n hM)
    exact hr.trans (by dsimp [D]; exact Nat.le_mul_of_pos_left _ (by omega))
  change (sparseCodes D R).card ≤ (D+1)^2 * 2^(n/s+1)
  by_cases hn : n = 0
  · subst n
    have h := sparseCodes_card_le 0 0
    simpa [D,R] using h.trans (by decide : (0+1)*∑ r ∈ Finset.range (0+1), (0:Nat).choose r ≤ 2)
  have hnr : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  let q : ℝ := (16:ℝ)*n/M
  have hq : 0 < q := by dsimp [q]; positivity
  have hdim : (16:ℝ)/M ≤ C := by
    have hle : (16:ℝ)/M ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
    exact hle.trans (by exact_mod_cast hC)
  have hD : q ≤ (D:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hdim hnr.le
    simpa [q,D,Nat.cast_mul,div_mul_eq_mul_div] using h
  have hR : (R:ℝ) ≤ q := by
    simpa [R,q,Nat.cast_mul] using
      (Nat.cast_div_le (m := 16*n) (n := M) (α := ℝ))
  have hbase : 4*(D:ℝ)/q = 4*(C:ℝ)*M/16 := by
    dsimp [D,q]
    push_cast
    field_simp
  have hlog : Real.logb 2 (4*(C:ℝ)*M/16) ≤
      Real.logb 2 (4*(C:ℝ)*M) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_self (by positivity) (by norm_num)
  have hbudget : (16:ℝ)/M * Real.log (4*(C:ℝ)*M/16) ≤
      Real.log 2 * (1/(s:ℝ)) := by
    have hh := (mul_le_mul_of_nonneg_left hlog
      (by positivity : (0:ℝ) ≤ 16/M)).trans (schedule_real_budget n)
    rw [Real.logb,← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))] at hh
    simpa [C,M,s,mul_comm] using hh
  have hbudget' : q * Real.log (4*(D:ℝ)/q) ≤ Real.log 2 * ((n:ℝ)/s) := by
    rw [hbase]
    have hh := mul_le_mul_of_nonneg_right hbudget hnr.le
    convert hh using 1 <;> (try dsimp [q]) <;> ring
  have hexp : (4*(D:ℝ)/q)^q ≤ (2:ℝ)^((n:ℝ)/s) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 4*(D:ℝ)/q),
      Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    simpa only [mul_comm] using hbudget'
  have hcount : ((sparseCodes D R).card:ℝ) ≤
      ((D:ℝ)+1)*∑ r ∈ range (R+1), (D.choose r:ℝ) := by
    exact_mod_cast sparseCodes_card_le D R
  have hchoose : ∑ r ∈ range (R+1), (D.choose r:ℝ) ≤
      ((R:ℝ)+1)*(2:ℝ)^((n:ℝ)/s) := by
    calc
      _ ≤ ∑ _r ∈ range (R+1), (2:ℝ)^((n:ℝ)/s) := by
        apply sum_le_sum
        intro r hr
        exact (BranchTree.choose_le_rpow_real D r hq hD
          ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans hR)).trans hexp
      _ = _ := by simp
  have hpref : (D:ℝ)+1 ≤ (D:ℝ)+1 := le_rfl
  have hr' : (R:ℝ)+1 ≤ (D:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hrD 1
  have hround : (n:ℝ)/s ≤ ((n/s+1:Nat):ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hs : (0:ℝ)<s)).mpr
    exact_mod_cast (show n ≤ (n/s+1)*s by
      have hm := Nat.mod_lt n hs
      have hd := Nat.div_add_mod n s
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/s) s]
      omega)
  have hpow : (2:ℝ)^((n:ℝ)/s) ≤ (2:ℝ)^(n/s+1:Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hround
  have hh : ((sparseCodes D R).card:ℝ) ≤
      ((D:ℝ)+1)^2*(2:ℝ)^(n/s+1:Nat) := by
    calc
      _ ≤ ((D:ℝ)+1)*(((R:ℝ)+1)*(2:ℝ)^((n:ℝ)/s)) :=
        hcount.trans (mul_le_mul_of_nonneg_left hchoose (by positivity))
      _ ≤ ((D:ℝ)+1)*(((D:ℝ)+1)*(2:ℝ)^(n/s+1:Nat)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hr' hpow (Real.rpow_nonneg (by norm_num) _) (by positivity)) (by positivity)
      _ = _ := by ring
  exact_mod_cast hh

set_option maxHeartbeats 1000000 in
theorem scheduled_address_polynomial (n : Nat) :
    (sparseCodes (depthLimit n) (rightLimit n)).card ≤
      visitPolynomial n * 2^(n/scheduleScale n+1) := by
  apply (scheduled_address_capacity n).trans
  apply Nat.mul_le_mul_right
  unfold depthLimit visitPolynomial
  apply Nat.pow_le_pow_left _ 2
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (scale_le n) 2)

/-- Cardinality follows from the concrete occurrence injection, not
ConcreteDerivation.scheduled_visit_bound. -/
set_option maxHeartbeats 1000000 in
theorem scheduled_visit_count_from_injection {n : Nat} {f : GIR.CNF.Formula}
    {F : TFormula n} {t : BranchTree.Tree}
    (ht : ConcreteDerivation (sparsificationThreshold n) f F t)
    (k : Nat) (hk : k = t.nodeCount) :
    k ≤ visitPolynomial n * 2^(n/scheduleScale n+1) := by
  have hm : 2 ≤ sparsificationThreshold n := by
    have := sparsificationThreshold_ge n; omega
  have hv := ht.normalized
  apply (visit_count_le_codes t k (depthLimit n) (rightLimit n) hk ?_ ?_).trans
    (scheduled_address_polynomial n)
  · intro p hp
    obtain ⟨G,hG⟩ := ht.selectedPaths p hp
    simpa [depthLimit] using hG.length_le hm hv.antichain hv.not_tautological hv.width
  · intro p hp
    rw [BranchTree.card_bPositions_eq_count]
    obtain ⟨G,hG⟩ := ht.selectedPaths p hp
    apply (Nat.le_div_iff_mul_le (by omega : 0 < sparsificationThreshold n)).mpr
    simpa [rightLimit] using hG.count_true_mul_le hm hv.antichain hv.not_tautological hv.width

#print axioms scheduled_address_capacity
#print axioms scheduled_visit_count_from_injection
end GIR.Complexity.ExecutionInjection
