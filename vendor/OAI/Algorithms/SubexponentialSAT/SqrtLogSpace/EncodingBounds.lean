import OAI.Algorithms.SubexponentialSAT.Encoding
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget
namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

@[simp] theorem count_empty (n : ℕ) : SAT.count (∅ : SAT.CNF (Fin n)) = 2 ^ n := by
  simp [SAT.count, SAT.satisfyingAssignments, SAT.Assignment]

theorem count_zero_variables (F : SAT.CNF (Fin 0)) :
    SAT.count F = if F = ∅ then 1 else 0 := by
  by_cases hF : F = ∅
  · simp [hF]
  · rw [ite_eq_right hF]
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hCempty : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro literal _
      exact Fin.elim0 literal.variable
    exact (SAT.count_eq_zero_iff F).mpr
      (SAT.not_satisfiable_of_empty_mem (hCempty ▸ hC))

theorem encoding_le_declaredSize_sq {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) :
    Encoding.formulaBitLength F + 1 ≤ (8 * k + 7) * (n + F.card + 1) ^ 2 := by
  let N := n + F.card + 1
  have hN : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
  have hsmall : n + 3 + 4 * F.card ≤ 7 * N ^ 2 := by
    have : n + 3 + 4 * F.card ≤ 7 * N := by dsimp [N]; omega
    exact this.trans (Nat.mul_le_mul_left 7 hN)
  have hproduct : (n + 1) * F.card ≤ N ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul
      (show n + 1 ≤ N by dsimp [N]; omega)
      (show F.card ≤ N by dsimp [N]; omega)
  calc
    Encoding.formulaBitLength F + 1 ≤ n + 3 + (4 + (8 * n + 8) * k) * F.card := by
      have h := Encoding.formulaBitLength_upper F hw
      omega
    _ = (n + 3 + 4 * F.card) + 8 * k * ((n + 1) * F.card) := by ring
    _ ≤ 7 * N ^ 2 + 8 * k * N ^ 2 :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left (8 * k) hproduct)
    _ = (8 * k + 7) * N ^ 2 := by ring

theorem encoding_pow_le_declaredSize {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) (d : ℕ) :
    ((Encoding.formulaBitLength F : ℝ) + 1) ^ d ≤
      ((8 * k + 7 : ℕ) : ℝ) ^ d * ((n + F.card + 1 : ℕ) : ℝ) ^ (2 * d) := by
  have h : (Encoding.formulaBitLength F : ℝ) + 1 ≤
      ((8 * k + 7 : ℕ) : ℝ) * ((n + F.card + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast encoding_le_declaredSize_sq F hw
  calc
    ((Encoding.formulaBitLength F : ℝ) + 1) ^ d ≤
        (((8 * k + 7 : ℕ) : ℝ) * ((n + F.card + 1 : ℕ) : ℝ) ^ 2) ^ d :=
      pow_le_pow_left₀ (by positivity) h d
    _ = _ := by rw [mul_pow, ← pow_mul]

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
