import GIR.Complexity.Mathematical.UniformResourceEnvelope
import GIR.Complexity.Mathematical.NestedExecutionArithmetic

/-! Uniform scheduled reserve for physical enumeration. The earlier
terminalEnvelope controls structural visits and arithmetic dimensions.
A worst-case *single* cluster callback count is not inferred from a
sum of structural receipts: explicitly retain the proved balance
exponent. The enlarged envelope still has a single sublinear exponent
for all terminals under the original-input schedule. -/
namespace GIR.Complexity.Mathematical.ScheduledExecutionEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open GIR.SAT.Sparsification
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram Section46 PreparedBatchProduction
open DisjointBranch
open ScheduledBatchVolume BatchVolumeArithmetic
open UniformResourceEnvelope

/-- Uniform bound on the explicit cluster-balance exponent. -/
theorem clusterBound_uniform (C : Nat) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
        clusterBound 1 (scheduleRate n) (scheduleRate n) N ≤ H n := by
  let A := fun n => n*(C*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1
  let S := fun n => 2^(5+51200*(scheduleScale n)^20)
  have hA : SublinearExponent A := scheduled_principal_sublinear C
  have hS : SublinearExponent S := scheduled_slack_envelope_sublinear
  refine ⟨fun n => A n+S n,sublinearExponent_add hA hS,?_⟩
  intro n N hN
  let r := scheduleRate n
  let s := scheduleScale n
  let k := scheduleWidth n
  have hcluster : N/r ≤ A n := by
    have h1 : C*s^4*n ≤ n*(C*s^4*(s.log2+1)) := by
      calc
        _ = n*(C*s^4)*1 := by simp only [Nat.mul_one]; ac_rfl
        _ ≤ n*(C*s^4)*(s.log2+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [Nat.mul_assoc]
    have hd := Nat.div_le_div_right (c:=r) (hN.trans h1)
    change N/r ≤ (n*(C*s^4*(s.log2+1)))/r at hd
    change N/r ≤ (n*(C*s^4*(s.log2+1)))/r+1
    omega
  have hslack : schemeSlack r k ≤ S n := scheduledSlack_le n
  exact Nat.add_le_add hcluster hslack

def assignmentReserve (n : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Nat :=
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  2^(clusterBound 1 r r t.n)

def executionEnvelope (n : Nat) (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) : Nat :=
  terminalEnvelope n F+assignmentReserve n F

theorem executionEnvelope_uniform :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)),
        OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        executionEnvelope n F ≤ K*(n+3)^390*2^(H n) := by
  obtain ⟨C,hC⟩ := UniformCount.terminal_dimensions
  obtain ⟨A,E,hE,he⟩ := terminalEnvelope_uniform
  obtain ⟨J,hJ,hj⟩ := clusterBound_uniform C
  refine ⟨A+1,fun n => E n+J n,sublinearExponent_add hE hJ,?_⟩
  intro n F hw ht
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  obtain ⟨hN,_,_⟩ := hC n F hw ht
  have h0 := he n F hw ht
  have h1 : assignmentReserve n F ≤ 2^(J n) :=
    Nat.pow_le_pow_right (by decide) (hj n t.n hN)
  have h2 : 2^(E n) ≤ 2^(E n+J n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^(J n) ≤ 2^(E n+J n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 1 ≤ (n+3)^390 := Nat.one_le_pow _ _ (by omega)
  have h4 : 2^(J n) ≤ (n+3)^390*2^(E n+J n) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hx h3
  unfold executionEnvelope
  calc
    _ ≤ A*(n+3)^390*2^(E n+J n)+(n+3)^390*2^(E n+J n) :=
      Nat.add_le_add (h0.trans (Nat.mul_le_mul_left _ h2)) (h1.trans h4)
    _ = (A+1)*(n+3)^390*2^(E n+J n) := by
      simp only [Nat.add_mul,Nat.one_mul]

theorem executionPolynomial_uniform (K p : Nat) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)),
        OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        K*(executionEnvelope n F)^p ≤ A*(n+3)^(390*p)*2^(H n) := by
  obtain ⟨B,E,hE,hB⟩ := executionEnvelope_uniform
  refine ⟨K*B^p,fun n => p*E n,CoarseStreamEnvelope.fixed_power_sublinear p E hE,?_⟩
  intro n F hw ht
  calc
    _ ≤ K*(B*(n+3)^390*2^(E n))^p :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hB n F hw ht) p)
    _ = _ := UniformResourceArithmetic.fixedPower B (n+3) (E n) p K

/-- A mask tree visits no more nodes than the unpruned binary tree.
This includes rejected assignments and all internal nodes. -/
theorem maskNodes_add_one_le_full (n cap : Nat) : maskNodeCount n cap+1 ≤ 2^(n+1) := by
  induction n generalizing cap with
  | zero => simp [maskNodeCount]
  | succ n ih =>
    have h0 := ih cap
    have h1 := ih (cap-1)
    rw [show n+1+1 = (n+1)+1 by rfl,Nat.pow_succ]
    simp only [maskNodeCount]
    split <;> omega

theorem maskNodes_le_full (n cap : Nat) : maskNodeCount n cap ≤ 2^(n+1) :=
  Nat.le_trans (Nat.le_succ _) (maskNodes_add_one_le_full n cap)

/-- The scheduled *physical assignment controller* has a uniform node
bound, not just a bound on accepted assignments. -/
theorem scheduledAssignmentNodes_le (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (axis color : Nat)
    (ha : axis < (preparedView (scheduledPrepared 1 r r N f)).width)
    (hc : color < (preparedView (scheduledPrepared 1 r r N f)).colors) :
    let w := clusterVariableCount (preparedView (scheduledPrepared 1 r r N f)) axis color
    maskNodeCount w w ≤ 2*2^(clusterBound 1 r r N) := by
  dsimp only
  have h := scheduled_clusterVariables_le 1 r r N f (by decide) (by omega) (by omega) hv axis color ha hc
  have h' := maskNodes_le_full
    (clusterVariableCount (preparedView (scheduledPrepared 1 r r N f)) axis color)
    (clusterVariableCount (preparedView (scheduledPrepared 1 r r N f)) axis color)
  exact h'.trans (by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) h))

#print axioms clusterBound_uniform
#print axioms executionEnvelope_uniform
#print axioms executionPolynomial_uniform
#print axioms maskNodes_le_full
#print axioms scheduledAssignmentNodes_le
end GIR.Complexity.Mathematical.ScheduledExecutionEnvelope
