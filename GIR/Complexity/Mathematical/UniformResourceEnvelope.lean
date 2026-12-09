import GIR.Complexity.Mathematical.ProducerResources

/-! Common allowance for the scheduled geographic charges and physical
producer dimensions. This is an arithmetic instantiation, not a
trace theorem for an unimplemented producer. -/
namespace GIR.Complexity.Mathematical.UniformResourceEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open GIR.SAT.Sparsification
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram Section46 PreparedBatchProduction
open DisjointBranch
open ScheduledBatchVolume BatchVolumeArithmetic

def terminalEnvelope (n : Nat) (F : SAT.CNF (Fin n)) : Nat :=
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  UniformCount.geographicCharge n F +
    ProducerResources.producerDimension (scheduleRate n) t.n t.formula + 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem terminalEnvelope_uniform :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : SAT.CNF (Fin n)), SAT.WidthAtMost 3 F →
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
  have he : 2^(E n) ≤ 2^(E n+J n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hj : 2^(J n) ≤ 2^(E n+J n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hx : (n+3)^75 ≤ (n+3)^390 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hpos : 1 ≤ (n+3)^390*2^(E n+J n) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
  change UniformCount.geographicCharge n F +
    ProducerResources.producerDimension (scheduleRate n) t.n t.formula + 1 ≤ _
  calc
    _ ≤ A*(n+3)^390*2^(E n) + B*(n+3)^75*2^(J n) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hg hp) 1
    _ ≤ A*(n+3)^390*2^(E n+J n) +
        B*(n+3)^390*2^(E n+J n) + (n+3)^390*2^(E n+J n) :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ he)
          (Nat.mul_le_mul (Nat.mul_le_mul_left B hx) hj)) hpos
    _ = (A+B+1)*(n+3)^390*2^(E n+J n) := by ring

private theorem expand_power (A X H p K : Nat) :
    K*(A*X^390*2^H)^p =
      (K*A^p)*X^(390*p)*2^(p*H) := by
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm H p]
  ac_rfl

/-- Fixed polynomial simulation costs preserve the uniform rate.
Actual trace domination is a separate obligation for each command. -/
theorem terminalPolynomial_uniform (K p : Nat) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : SAT.CNF (Fin n)), SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        K*(terminalEnvelope n F)^p ≤ A*(n+3)^(390*p)*2^(H n) := by
  obtain ⟨B,E,hE,hB⟩ := terminalEnvelope_uniform
  refine ⟨K*B^p,fun n => p*E n,CoarseStreamEnvelope.fixed_power_sublinear p E hE,?_⟩
  intro n F hw ht
  calc
    _ ≤ K*(B*(n+3)^390*2^(E n))^p :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hB n F hw ht) p)
    _ = _ := expand_power B (n+3) (E n) p K

#print axioms terminalEnvelope_uniform
#print axioms terminalPolynomial_uniform
end GIR.Complexity.Mathematical.UniformResourceEnvelope
