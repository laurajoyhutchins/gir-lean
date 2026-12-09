import GIR.Complexity.Parameters.ParameterWord
import GIR.Complexity.Parameters.UniformParameters
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram

/-! Connect the binary schedule prefix to the recovered width-three finite
threshold program. The prefix itself still needs compilation; the trace
below is precisely the upstream program, starting from the computed word. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ParametersProgram

theorem scheduleWord_matches_scale (w : List Bool) :
    toNat (scheduleWord w) = scheduleScale (toNat w) := scheduleWord_value w

theorem scheduleWord_threshold_reciprocal (w : List Bool)
    (h : (0 : ℚ) < 1 / (scheduleScale (toNat w) : ℚ)) :
    SparseBudget.chooseForSigma 3 (1 / (scheduleScale (toNat w) : ℚ)) h =
      SparseBudget.chooseM 3 1 (toNat (scheduleWord w)) (by decide) := by
  rw [scheduleWord_matches_scale]
  exact SparseBudget.chooseForSigma_reciprocal 3 _ (by
    have hs := scheduleScale_ge (toNat w)
    omega) h

/-- Fixed clause-width program, uniform constant in the original input
word. Time and prefix space here describe the threshold trace alone. -/
theorem scheduledThreshold_execution_space :
    ∃ K : Nat, ∀ w : List Bool,
      ∃ t rf M B,
        Trace (SparseBudgetProgram.program 3) t
          (initial (SparseBudgetProgram.program 3) (scheduleWord w))
          ((state rf (SparseBudgetProgram.outputWords (scheduleWord w) M B)).withPC none) ∧
        t ≤ K * (w.length+5)^3 ∧
        toNat M = SparseBudget.chooseM 3 1 (scheduleScale (toNat w)) (by decide) ∧
        toNat B = 4 * toNat M ^ 2 ∧
        ∀ prefixSteps intermediate, prefixSteps ≤ t →
          Trace (SparseBudgetProgram.program 3) prefixSteps
            (initial (SparseBudgetProgram.program 3) (scheduleWord w)) intermediate →
          dataBits intermediate ≤ K * (w.length+5)^3 := by
  obtain ⟨K,hK⟩ := SparseBudgetProgram.program_execution_space 3 (by decide)
  refine ⟨K, ?_⟩
  intro w
  obtain ⟨t,rf,M,B,ht,hTime,hM,hB,hSpace⟩ :=
    hK (scheduleWord w) (scheduleWord_positive w)
  have hlen : (scheduleWord w).length+1 ≤ w.length+5 := by
    have hh := scheduleWord_length w
    omega
  have hbound := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlen 3)
  refine ⟨t,rf,M,B,ht,hTime.trans hbound,?_,?_,?_⟩
  · simpa only [scheduleWord_matches_scale] using hM
  · exact hB
  · intro prefixSteps intermediate hp ht'
    exact (hSpace prefixSteps intermediate hp ht').trans hbound

#print axioms scheduleWord_matches_scale
#print axioms scheduleWord_threshold_reciprocal
#print axioms scheduledThreshold_execution_space
end GIR.Complexity
