import GIR.Complexity.Mathematical.ProducerResources
import GIR.Complexity.Mathematical.UniformResourceArithmetic

/-! Common allowance for the scheduled geographic charges and physical
producer dimensions. This is an arithmetic instantiation, not a
trace theorem for an unimplemented producer. -/
namespace GIR.Complexity.Mathematical.UniformResourceEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open Section46 PreparedBatchProduction DisjointBranch
open ScheduledBatchVolume

def terminalEnvelope (n : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Nat :=
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  UniformCount.geographicCharge n F +
    ProducerResources.producerDimension (scheduleRate n) t.n t.formula + 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem terminalEnvelope_uniform :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        terminalEnvelope n F ≤ K*(n+3)^390*2^(H n) := by
  obtain ⟨C,hC⟩ := UniformCount.terminal_dimensions
  obtain ⟨A,E,hE,ha⟩ := UniformCount.geographicCharge_uniform
  obtain ⟨B,J,hJ,hb⟩ := ProducerResources.uniform_producerDimension C
  refine ⟨A+B+1,fun n => E n+J n,sublinearExponent_add hE hJ,?_⟩
  intro n F hw ht
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  obtain ⟨hN,hm,_⟩ := hC n F hw ht
  have hg := ha n F hw ht
  have hp := hb n t.n hN t.formula hm
  change UniformCount.geographicCharge n F +
    ProducerResources.producerDimension (scheduleRate n) t.n t.formula + 1 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add hg hp) 1).trans
    (UniformResourceArithmetic.combine A B (n+3) (E n) (J n) (by omega))

/-- Fixed polynomial simulation costs preserve the uniform rate.
Actual trace domination is a separate obligation for each command. -/
theorem terminalPolynomial_uniform (K p : Nat) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)), OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        K*(terminalEnvelope n F)^p ≤ A*(n+3)^(390*p)*2^(H n) := by
  obtain ⟨B,E,hE,hB⟩ := terminalEnvelope_uniform
  refine ⟨K*B^p,fun n => p*E n,CoarseStreamEnvelope.fixed_power_sublinear p E hE,?_⟩
  intro n F hw ht
  calc
    _ ≤ K*(B*(n+3)^390*2^(E n))^p :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hB n F hw ht) p)
    _ = _ := UniformResourceArithmetic.fixedPower B (n+3) (E n) p K

end GIR.Complexity.Mathematical.UniformResourceEnvelope
