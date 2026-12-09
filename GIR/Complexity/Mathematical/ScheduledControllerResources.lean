import GIR.Complexity.Mathematical.ScheduledExecutionEnvelope
import GIR.Complexity.Mathematical.PhysicalServiceArithmetic

/-! Actual scheduled controller dimensions, independently of any
unimplemented services. The two advice controllers use the same
adviceNodeCount and the mask controller uses maskNodeCount. Singleton
axis/color/factor/occupied-slot controllers charge one root plus one
node per digit. This module deliberately does not infer a trace from
a bound on mathematical objects. -/
namespace GIR.Complexity.Mathematical.ScheduledControllerResources
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open GIR.SAT.Sparsification
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram Section46 PreparedBatchProduction
open DisjointBranch ScheduledBatchVolume BatchVolumeArithmetic
open UniformResourceEnvelope ScheduledExecutionEnvelope

/-- Fixed-rate reserve. The factor 16 absorbs the constant surcharge
in every measured choice/mask controller; it is not schedule-dependent. -/
def reserve (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  16*(UniformCount.enumerationCharge r N f+
    UniformCount.consumerAllowance r N f+
    ProducerResources.producerDimension r N f+
    2^(clusterBound 1 r r N)+1)

theorem reserve_pos (r N : Nat) (f : GIR.CNF.Formula) : 1 ≤ reserve r N f := by
  unfold reserve
  exact Nat.mul_pos (by decide : 0 < 16) (Nat.zero_lt_succ _)

/-- Sum of the physical radix lengths is bounded by the node count
when each actual domain is nonempty. No product-cardinality estimate
or extra exponential is needed to charge unary cursor scans. -/
theorem adviceRadixSum_le (ds : List (List α)) (h : ∀ d ∈ ds, d ≠ []) :
    (ds.map List.length).sum+1 ≤ adviceNodeCount ds := by
  induction ds with
  | nil => simp [adviceNodeCount]
  | cons d ds ih =>
    have hd : 1 ≤ d.length := by
      cases d with
      | nil => exact False.elim (h [] (by simp) rfl)
      | cons x xs => simp
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hm := Nat.mul_le_mul_left d.length ht
    have hsum : (ds.map List.length).sum ≤ d.length*(ds.map List.length).sum := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right ((ds.map List.length).sum) hd
    rw [Nat.mul_add,Nat.mul_one] at hm
    simp only [List.map_cons,List.sum_cons,adviceNodeCount]
    omega

theorem adviceDomainCount_le_sum (ds : List (List α)) (h : ∀ d ∈ ds, d ≠ []) :
    ds.length ≤ (ds.map List.length).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : 1 ≤ d.length := by
      cases d with
      | nil => exact False.elim (h [] (by simp) rfl)
      | cons x xs => simp
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem numericDimension_le (r N : Nat) (f : GIR.CNF.Formula) :
    3*N+1 ≤ ProducerResources.producerDimension r N f := by
  let X := N+f.length+universalK (4*r)+r+2
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hNX : N+1 ≤ X := by dsimp [X]; omega
  have hpow : X ≤ X^5 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < X) (show 1 ≤ 5 by decide)
    simpa only [Nat.pow_one] using h
  change 3*N+1 ≤ totalOverhead r (N+f.length+1)+2000*X^5
  omega

theorem member_length_le_sum (bs : List (List α)) (b : List α) (h : b ∈ bs) :
    b.length ≤ (bs.map List.length).sum := by
  induction bs with
  | nil => simp at h
  | cons c cs ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl|h
    · omega
    · have ht := ih h
      omega

/-- Each physical advice or mask tree is individually bounded by
the existing enumeration charge (not merely the number of batches). -/
theorem prefix_nodes_le (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared 1 r r N f
    let s := preparedView p
    adviceNodeCount s.domains ≤ UniformCount.enumerationCharge r N f ∧
      maskNodeCount s.incidences.length (scheduledCap 1 r r N) ≤
        UniformCount.enumerationCharge r N f := by
  dsimp only
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let D := domainCard s.domains
  let J := adviceNodeCount s.domains
  let V := maskNodeCount s.incidences.length (scheduledCap 1 r r N)
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hD : 1 ≤ D := domainCard_pos _ (hintDomains_nonempty p)
  have hw : 1 ≤ s.width := by
    change 1 ≤ 2*p.placement.k
    rw [hs.dimensions.2]
    have hk := scheduled_k_pos r (by omega)
    omega
  have hDw : 1 ≤ D*s.width := Nat.mul_pos (by omega) (by omega)
  have hDD : 1 ≤ D*s.width*D := Nat.mul_pos (by omega) (by omega)
  have hV : V ≤ D*s.width*D*V := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right V hDD
  change J ≤ prefixVisits D J s.width V ∧ V ≤ prefixVisits D J s.width V
  unfold prefixVisits
  omega

/-- Common concrete node and surcharge bounds. Factor counts and
occupied candidate counts are bounded by their actual source lists;
their equality to the live runtime radix is a service invariant. -/
structure Bounds (r N : Nat) (f : GIR.CNF.Formula) : Prop where
  adviceNodes : adviceNodeCount (preparedView (scheduledPrepared 1 r r N f)).domains ≤ reserve r N f
  adviceSurcharge : 3*(((preparedView (scheduledPrepared 1 r r N f)).domains.map List.length).sum)+13 ≤ reserve r N f
  adviceArchive : ((preparedView (scheduledPrepared 1 r r N f)).domains.map List.length).sum+
    (preparedView (scheduledPrepared 1 r r N f)).domains.length ≤ reserve r N f
  axisNodes : 1+(preparedView (scheduledPrepared 1 r r N f)).width ≤ reserve r N f
  axisSurcharge : 3*(preparedView (scheduledPrepared 1 r r N f)).width+13 ≤ reserve r N f
  maskNodes : maskNodeCount (preparedView (scheduledPrepared 1 r r N f)).incidences.length
    (scheduledCap 1 r r N) ≤ reserve r N f
  colorNodes : 1+(preparedView (scheduledPrepared 1 r r N f)).colors ≤ reserve r N f
  colorSurcharge : 3*(preparedView (scheduledPrepared 1 r r N f)).colors+13 ≤ reserve r N f
  assignmentNodes : ∀ axis color,
    axis < (preparedView (scheduledPrepared 1 r r N f)).width →
    color < (preparedView (scheduledPrepared 1 r r N f)).colors →
    let w := clusterVariableCount (preparedView (scheduledPrepared 1 r r N f)) axis color
    maskNodeCount w w ≤ reserve r N f
  maskSurcharge : 11 ≤ reserve r N f
  factorLoop : ∀ m, m ≤ (preparedView (scheduledPrepared 1 r r N f)).predicates.length+
    (preparedView (scheduledPrepared 1 r r N f)).incidences.length →
    1+m ≤ reserve r N f ∧ 3*m+13 ≤ reserve r N f
  candidateLoop : ∀ (b : List Slot), b ∈ (scheduledPrepared 1 r r N f).blocks →
    1+b.length ≤ reserve r N f ∧ 3*b.length+13 ≤ reserve r N f

set_option maxHeartbeats 2000000 in
theorem scheduled_bounds (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    Bounds r N f := by
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let M := ProducerResources.producerDimension r N f
  let E := UniformCount.enumerationCharge r N f
  let C := UniformCount.consumerAllowance r N f
  let B := 2^(clusterBound 1 r r N)
  let R := reserve r N f
  have hR : R = 16*(E+C+M+B+1) := rfl
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have ⟨hJ,hV⟩ := prefix_nodes_le r N f hr hv
  change adviceNodeCount s.domains ≤ E at hJ
  change maskNodeCount s.incidences.length (scheduledCap 1 r r N) ≤ E at hV
  have hsum := adviceRadixSum_le s.domains (hintDomains_nonempty p)
  have hlen := adviceDomainCount_le_sum s.domains (hintDomains_nonempty p)
  have ⟨hw,_,_,_,hF,hc,_,_,_,_⟩ := ProducerResources.producer_dimensions r N f hr hv
  change s.width ≤ M at hw
  change s.predicates.length+s.incidences.length ≤ M at hF
  change s.colors ≤ M at hc
  have hnum := numericDimension_le r N f
  change 3*N+1 ≤ M at hnum
  have hslots := (prepared_dimensions_le 1 r r N f hv).2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change adviceNodeCount s.domains ≤ R
    omega
  · change 3*(s.domains.map List.length).sum+13 ≤ R
    omega
  · change (s.domains.map List.length).sum+s.domains.length ≤ R
    omega
  · change 1+s.width ≤ R
    omega
  · change 3*s.width+13 ≤ R
    omega
  · change maskNodeCount s.incidences.length (scheduledCap 1 r r N) ≤ R
    omega
  · change 1+s.colors ≤ R
    omega
  · change 3*s.colors+13 ≤ R
    omega
  · intro a c ha hc'
    have h := scheduledAssignmentNodes_le r N f hr hv a c ha hc'
    change maskNodeCount (clusterVariableCount s a c) (clusterVariableCount s a c) ≤ 2*B at h
    change maskNodeCount (clusterVariableCount s a c) (clusterVariableCount s a c) ≤ R
    omega
  · change 11 ≤ R
    omega
  · intro m hm
    change m ≤ s.predicates.length+s.incidences.length at hm
    change 1+m ≤ R ∧ 3*m+13 ≤ R
    omega
  · intro b hb
    have h := member_length_le_sum p.blocks b hb
    change (p.blocks.map List.length).sum ≤ 3*N at hslots
    change 1+b.length ≤ R ∧ 3*b.length+13 ≤ R
    omega

/-- The fixed-rate reserve is a fixed multiple of the already qualified
uniform execution envelope at every actual canonical terminal. -/
theorem reserve_le_executionEnvelope (n : Nat)
    (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
    reserve (scheduleRate n) t.n t.formula ≤ 16*executionEnvelope n F := by
  dsimp only
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  let r := scheduleRate n
  let M := ProducerResources.producerDimension r t.n t.formula
  let E := UniformCount.enumerationCharge r t.n t.formula
  let C := UniformCount.consumerAllowance r t.n t.formula
  let B := 2^(clusterBound 1 r r t.n)
  let P := preparationVisits r t.n t.formula
  let Q := ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum
  change 16*(E+C+M+B+1) ≤ 16*(P+Q+E+C+M+1+B)
  omega

theorem reservePolynomial_uniform (K p : Nat) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)),
        OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
        K*(reserve (scheduleRate n) t.n t.formula)^p ≤
          A*(n+3)^(390*p)*2^(H n) := by
  obtain ⟨A,H,hH,hA⟩ := executionPolynomial_uniform (K*16^p) p
  refine ⟨A,H,hH,?_⟩
  intro n F hw ht
  dsimp only
  calc
    _ ≤ K*(16*executionEnvelope n F)^p :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left (reserve_le_executionEnvelope n F) p)
    _ = (K*16^p)*(executionEnvelope n F)^p := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ _ := hA n F hw ht

open GIR.Complexity.NestedExecutionArithmetic

/-- Fixed worst-case stage list for the actual eight-layer controller
nest. Each localWork allowance represents all work outside the child
controller, including resets, archive copies and branch dispatch.
The factor and occupied-slot radices vary across visits, so use their
proved maximum dimensions, not the radix of an arbitrarily chosen visit.
Any extra internal enumeration in a service is charged to localWork. -/
def stages (r N : Nat) (f : GIR.CNF.Formula) (localWork : Nat) : List Stage :=
  let s := preparedView (scheduledPrepared 1 r r N f)
  let F := s.predicates.length+s.incidences.length
  let advice := Stage.mk (adviceNodeCount s.domains)
    (3*(s.domains.map List.length).sum+13) localWork
  let singleton := fun m => Stage.mk (1+m) (3*m+13) localWork
  [advice, singleton s.width, advice,
    ⟨maskNodeCount s.incidences.length (scheduledCap 1 r r N),11,localWork⟩,
    singleton s.colors,
    ⟨2*2^(clusterBound 1 r r N),11,localWork⟩,
    singleton F, singleton (3*N)]

def budget (r N : Nat) (f : GIR.CNF.Formula) (localWork : Nat) : Nat :=
  nested (stages r N f localWork) localWork

theorem stages_length (r N : Nat) (f : GIR.CNF.Formula) (L : Nat) :
    (stages r N f L).length = 8 := rfl

/-- All numeric stage maxima, including the unpruned assignment reserve,
are covered by the same reserve. The local allowance is an explicit
hypothesis, not an assumed executable service. -/
theorem stages_admitted (r N : Nat) (f : GIR.CNF.Formula) (S : Nat)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (hS : reserve r N f ≤ S) :
    ∀ st ∈ stages r N f S, Admitted (reserve r N f) S st := by
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let R := reserve r N f
  let M := ProducerResources.producerDimension r N f
  let E := UniformCount.enumerationCharge r N f
  let C := UniformCount.consumerAllowance r N f
  let B := 2^(clusterBound 1 r r N)
  have hR : R = 16*(E+C+M+B+1) := rfl
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hs := scheduled_bounds r N f hr hv
  have hnum := numericDimension_le r N f
  change 3*N+1 ≤ M at hnum
  have hassign : 2*B ≤ R := by omega
  have hslots : 1+3*N ≤ R ∧ 3*(3*N)+13 ≤ R := by omega
  have hF := hs.factorLoop (s.predicates.length+s.incidences.length) (by rfl)
  have hadvice : Admitted R S ⟨adviceNodeCount s.domains,
      3*(s.domains.map List.length).sum+13,S⟩ :=
    ⟨hs.adviceNodes,hs.adviceSurcharge.trans hS,Nat.le_refl _⟩
  have haxis : Admitted R S ⟨1+s.width,3*s.width+13,S⟩ :=
    ⟨hs.axisNodes,hs.axisSurcharge.trans hS,Nat.le_refl _⟩
  have hmask : Admitted R S ⟨maskNodeCount s.incidences.length
      (scheduledCap 1 r r N),11,S⟩ :=
    ⟨hs.maskNodes,hs.maskSurcharge.trans hS,Nat.le_refl _⟩
  have hcolor : Admitted R S ⟨1+s.colors,3*s.colors+13,S⟩ :=
    ⟨hs.colorNodes,hs.colorSurcharge.trans hS,Nat.le_refl _⟩
  have hassignment : Admitted R S ⟨2*B,11,S⟩ :=
    ⟨hassign,hs.maskSurcharge.trans hS,Nat.le_refl _⟩
  have hfactor : Admitted R S ⟨1+(s.predicates.length+s.incidences.length),
      3*(s.predicates.length+s.incidences.length)+13,S⟩ :=
    ⟨hF.1,hF.2.trans hS,Nat.le_refl _⟩
  have hcand : Admitted R S ⟨1+3*N,3*(3*N)+13,S⟩ :=
    ⟨hslots.1,hslots.2.trans hS,Nat.le_refl _⟩
  intro st hm
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst st
  · exact hadvice
  · exact haxis
  · exact hadvice
  · exact hmask
  · exact hcolor
  · exact hassignment
  · exact hfactor
  · exact hcand

/-- The explicit scheduled eight-layer numerical budget. A proof that
the closed producer's Eval is dominated by this budget still requires
the concrete service contracts; no such trace is constructed here. -/
theorem budget_polynomial (r N : Nat) (f : GIR.CNF.Formula) (K p : Nat)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (hK : 1 ≤ K) (hp : 1 ≤ p) :
    budget r N f (K*(reserve r N f)^p) ≤
      (K*8^8)*(reserve r N f)^(p+8) := by
  let R := reserve r N f
  let S := K*R^p
  have hR := reserve_pos r N f
  have hpow : R ≤ R^p := by
    have h := Nat.pow_le_pow_right (by omega : 0 < R) hp
    simpa only [Nat.pow_one] using h
  have hS : R ≤ S := hpow.trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (R^p) hK)
  exact polynomial_le R K p S (stages r N f S) hR hK (Nat.le_refl _)
    (stages_admitted r N f S hr hv hS) (by rw [stages_length])

/-- The scheduled controller budget inherits a uniform subexponential
rate with no new parameter-dependent polynomial exponent. -/
theorem budget_uniform (K p : Nat) (hK : 1 ≤ K) (hp : 1 ≤ p) :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)),
        OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
        let r := scheduleRate n
        budget r t.n t.formula (K*(reserve r t.n t.formula)^p) ≤
          A*(n+3)^(390*(p+8))*2^(H n) := by
  obtain ⟨A,H,hH,hA⟩ := reservePolynomial_uniform (K*8^8) (p+8)
  obtain ⟨C,hC⟩ := UniformCount.terminal_dimensions
  refine ⟨A,H,hH,?_⟩
  intro n F hw ht
  let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
  obtain ⟨_,_,hv⟩ := hC n F hw ht
  exact (budget_polynomial (scheduleRate n) t.n t.formula K p
    (scheduleRate_ge n) hv hK hp).trans (hA n F hw ht)

/-- Instantiation at degree eleven for the explicitly enumerated local
numerical allowance. Not yet an execution theorem for the complete
producer: uncovered services must be proved bounded separately. -/
theorem exposedServiceBudget_uniform :
    ∃ A : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n (F : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)),
        OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost 3 F →
        SparsePriority.select F (scheduleThreshold n) = none →
        let t := GIR.SAT.Occurrence.reduce n (toGIR (canonicalRaw F))
        let r := scheduleRate n
        budget r t.n t.formula
          (PhysicalServiceArithmetic.coefficient*(reserve r t.n t.formula)^11) ≤
          A*(n+3)^7410*2^(H n) := by
  exact budget_uniform PhysicalServiceArithmetic.coefficient 11
    PhysicalServiceArithmetic.coefficient_pos (by decide)

#print axioms exposedServiceBudget_uniform

#print axioms stages_admitted
#print axioms budget_polynomial
#print axioms budget_uniform

#print axioms adviceRadixSum_le
#print axioms adviceDomainCount_le_sum
#print axioms numericDimension_le
#print axioms prefix_nodes_le
#print axioms scheduled_bounds
#print axioms reserve_le_executionEnvelope
#print axioms reservePolynomial_uniform
end GIR.Complexity.Mathematical.ScheduledControllerResources
