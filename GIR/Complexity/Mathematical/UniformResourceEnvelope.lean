import GIR.Complexity.Mathematical.ProducerResources
import GIR.Complexity.Mathematical.UniformCount
import GIR.Complexity.Mathematical.UniformResourceArithmetic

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

/-- Charge a polynomial terminal allowance on the actual DFS state;
the terminal bypasses are identical to the exact traversal. -/
def polynomialStateCharge (K p n : Nat) (s : State n) : Nat :=
  match s.pending with
  | [] => 0
  | node::_ =>
    match SparsePriority.select node.formula (scheduleThreshold n) with
    | some _ => 1
    | none => 1 + if node.formula = ∅ ∨ n = 0 then 0
      else K*(terminalEnvelope n node.formula)^p

private theorem polynomialStateCharge_bound (K p n : Nat)
    (root : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n))
    (hw : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 root)
    (B : Nat)
    (hB : ∀ F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n),
      OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
      SparsePriority.select F (scheduleThreshold n) = none →
      K*(terminalEnvelope n F)^p ≤ B)
    (s : State n) (hd : ∀ e ∈ s.pending,
      Descendant (scheduleThreshold n) root e.depth e.formula) :
    polynomialStateCharge K p n s ≤ 1+B := by
  unfold polynomialStateCharge
  split
  · omega
  · rename_i node rest hp
    have hnode : Descendant (scheduleThreshold n) root node.depth node.formula :=
      hd node (by rw [hp]; simp)
    split
    · omega
    · rename_i ht
      have h := hB node.formula (hnode.widthAtMost hw) ht
      split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Exact completed count and aggregate polynomial resource charge on
the same deterministic traversal and canonical terminal formulas.
This is a charge theorem, not a finite-machine execution theorem;
physical producer and raw-input/DFS simulation remain to be linked. -/
theorem uniform_polynomial_charged_count (K p : Nat) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : RawCNF n), (∀ C ∈ F, C.length ≤ 3) →
        let r := scheduleRate n
        let M := scheduleThreshold n
        let leaf := terminalRun (countCanonicalSparsificationLeaf (n:=n) 1 r r)
        let root := SAT.normalize (ExecCNF.formulaSet F)
        ∃ v W : Nat,
          countWithSparsification M 1 r r F = some (rawCount F) ∧
          UniformCount.ChargedVisits M leaf (polynomialStateCharge K p n)
            (initial root) v (rawCount F) W ∧
          W ≤ A*(n+3)^(6+390*p)*2^(H n) := by
  obtain ⟨A,H,hH,hterminal⟩ := terminalPolynomial_uniform K p
  obtain ⟨B,J,hJ,hvisit⟩ := ScheduledDFS.uniform_visit_envelope
  refine ⟨B*(A+1),fun n => J n+H n,sublinearExponent_add hJ hH,?_⟩
  intro n F hw
  let r := scheduleRate n
  let M := scheduleThreshold n
  let leaf := terminalRun (countCanonicalSparsificationLeaf (n:=n) 1 r r)
  let root := SAT.normalize (ExecCNF.formulaSet F)
  let σ : ℚ := 1/(scheduleScale n : ℚ)
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have hσ : 0 < σ := by unfold σ; positivity
  have hM : SparseBudget.chooseForSigma 3 σ hσ = M :=
    SparseBudget.chooseForSigma_reciprocal 3 (scheduleScale n) hs hσ
  have hr := schedule_parameters_valid n
  obtain ⟨v,hex,hfuel,hTrace,hRate⟩ :=
    countWithSparsification_actual_visit_bound F σ hσ hw 1 r r hr.1 hr.2.1 hr.2.2
  rw [hM] at hex hTrace hRate
  have hRate' : (v : ℝ) ≤
      ((SparseCharging.depthConstant 3 M*n+1 : Nat) : ℝ)^2 *
        (2:ℝ)^((n:ℝ)/scheduleScale n) := by
    have he : (σ:ℝ)*(n:ℝ) = (n:ℝ)/scheduleScale n := by
      simp [σ,div_eq_mul_inv,mul_comm]
    rw [he] at hRate
    exact hRate
  have hv := hvisit n v hRate'
  have hc : CompleteAtWidth M 3 leaf :=
    countSparsificationTerminal_complete_at_width M 1 r r hr.1 hr.2.1 hr.2.2
  have hroot : OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 root :=
    SAT.widthAtMost_of_subset (SAT.normalize_subset _) (formulaSet_width_le F hw)
  have hd : ∀ e ∈ (initial root).pending, Descendant M root e.depth e.formula := by
    intro e he
    simp only [initial,List.mem_singleton] at he
    subst e
    exact .root
  let P := A*(n+3)^(390*p)*2^(H n)
  obtain ⟨W,hW,hb⟩ := UniformCount.completedVisits_charged hTrace root hroot hc hd
    (polynomialStateCharge K p n) (1+P)
    (polynomialStateCharge_bound K p n root hroot P (hterminal n))
  refine ⟨v,W,hex,hW,?_⟩
  calc
    _ ≤ v*(1+P) := hb
    _ ≤ (B*(n+3)^6*2^(J n))*(1+P) := Nat.mul_le_mul_right _ hv
    _ ≤ B*(A+1)*(n+3)^(6+390*p)*2^(J n+H n) :=
      UniformResourceArithmetic.traversalProduct A B (n+3) (H n) (J n) (390*p) (by omega)

#print axioms polynomialStateCharge_bound
#print axioms uniform_polynomial_charged_count

#print axioms terminalEnvelope_uniform
#print axioms terminalPolynomial_uniform
end GIR.Complexity.Mathematical.UniformResourceEnvelope
