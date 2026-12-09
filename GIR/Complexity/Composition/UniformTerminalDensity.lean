import GIR.Complexity.Asymptotics.UniformBatchRate
import GIR.SAT.Sparsification.Density
import GIR.Results.ExactLeaf
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

/-! Discharge the actual reduced-terminal size hypothesis in the uniform
batch bound using the selected sparsification threshold, not an external
density constant depending on the input or the rate. -/
namespace GIR.Complexity
open GIR.Counting GIR.SAT.Occurrence GIR.Geography GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ScheduledBatchVolume

def scheduleThreshold (n : Nat) : Nat :=
  SparseBudget.chooseM 3 1 (scheduleScale n) (by decide)

theorem scheduleThreshold_ge (n : Nat) : 2 ≤ scheduleThreshold n :=
  (SparseBudget.chooseM_spec 3 1 (scheduleScale n) (by decide)).1

/-- One constant is chosen before the ambient size and all terminal
formulas, using the existing constructive selector's encoding bound. -/
theorem scheduleThreshold_quadratic :
    ∃ K : Nat, ∀ n, scheduleThreshold n ≤ K*(scheduleScale n)^2 := by
  obtain ⟨K,T,h⟩ := SparseBudget.choose_encoding_bounds 3
  exact ⟨K,fun n => (h 1 (scheduleScale n) (by decide)
    (by have := scheduleScale_ge n; omega)).1⟩

theorem uniform_terminal_density :
    ∃ C : Nat, ∀ n (F : RawCNF n),
      (∀ D ∈ F, D.Nodup) →
      (F.map ExecCNF.clauseSet).Nodup →
      (∀ D ∈ F, D.length ≤ 3) →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      (reduce n (toGIR F)).n ≤ C*(scheduleScale n)^4*n := by
  obtain ⟨K,hK⟩ := scheduleThreshold_quadratic
  refine ⟨4*K^2,?_⟩
  intro n F hC hF hw ht
  calc
    _ ≤ 4*(scheduleThreshold n)^2*n :=
      reduction_size_le F _ (scheduleThreshold_ge n) hC hF hw ht
    _ ≤ 4*(K*(scheduleScale n)^2)^2*n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hK n) 2))
    _ = _ := by ring

/-- Actual terminal batch counts have a common sublinear exponent.
Only raw terminal admission remains a premise; the density envelope
itself has been proved from the concrete selector and reduction. -/
theorem uniform_terminal_batch_rate :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : RawCNF n),
      (∀ D ∈ F, D.Nodup) →
      (F.map ExecCNF.clauseSet).Nodup →
      (∀ D ∈ F, D.length ≤ 3) →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      validInput n (toGIR F) = true →
      let r := reduce n (toGIR F)
      batchCount 1 (scheduleRate n) (scheduleRate n) r.n r.formula ≤
        (3*r.n/scheduleRate n+1)*(2*scheduleWidth n)*2^(H n) := by
  obtain ⟨C,hC⟩ := uniform_terminal_density
  obtain ⟨H,hH,hbatch⟩ := uniform_batch_rate C
  refine ⟨H,hH,?_⟩
  intro n F hnodup hF hw ht hv
  exact hbatch n _ (hC n F hnodup hF hw ht) _ (reduce_validGraph n (toGIR F) hv)

#print axioms scheduleThreshold_ge
#print axioms scheduleThreshold_quadratic
#print axioms uniform_terminal_density
#print axioms uniform_terminal_batch_rate
end GIR.Complexity
