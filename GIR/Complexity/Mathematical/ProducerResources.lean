import GIR.Complexity.Asymptotics.ScheduledDimensionBounds
import GIR.Complexity.Mathematical.TerminalDimensionBounds
import GIR.Complexity.Polynomial.ClusterFactorBudgets
import GIR.Complexity.Geography.EnumeratedAdviceBounds

/-! Actual scheduled factor resource bounds. The mass bound is on each
factor and each product prefix, rather than on the final signed
contraction (which may vanish). No new machine instruction is assumed. -/
namespace GIR.Complexity.Mathematical.ProducerResources
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ScheduledBatchVolume

private theorem zip_mem_left (xs : List α) (ys : List Bool) (z : α × Bool)
    (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at hz
      rcases hz with he | he
      · subst z; simp
      · exact List.mem_cons_of_mem _ (ih ys he)

def factorExponent (s : Scheme I H) (b : Nat) : Nat :=
  1+(b+1)*s.incidences.length

def colorExponent (s : Scheme I H) (b : Nat) : Nat :=
  s.variables.length+factorExponent s b*(s.predicates.length+s.incidences.length)

/-- One admitted assignment's actual factors, including remote linear
factors and complemented clause products. -/
theorem factor_mass (s : Scheme I H) (eta : H) (axis color : Nat)
    (mask : Mask) (x : Nat → Bool) (b : Nat)
    (hL : ∀ i ∈ s.incidences, ∀ remote,
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ 2^b)
    (p : Poly) (hp : p ∈ clusterFactors s eta axis color (s.incidences.zip mask) x) :
    coefficientMass p ≤ 2^(factorExponent s b) := by
  let sel := s.incidences.zip mask
  have hsel : sel.length ≤ s.incidences.length := by
    simp only [sel,List.length_zip]
    omega
  have hpow : 1+2^b ≤ 2^(b+1) := one_add_pow_two_le b
  unfold clusterFactors at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
    have h := schemeClausePart_mass_selected s eta axis row sel x (2^b)
      (fun t ht => hL t.1 (zip_mem_left _ _ t ht) false)
    have hlen := (List.length_filter_le (fun e => (s.edge e.1).1 == row) sel).trans hsel
    have h1 : (1+2^b)^((sel.filter fun e => (s.edge e.1).1 == row).length) ≤
        2^((b+1)*s.incidences.length) := by
      calc
        _ ≤ (1+2^b)^s.incidences.length := Nat.pow_le_pow_right (by omega) hlen
        _ ≤ (2^(b+1))^s.incidences.length := Nat.pow_le_pow_left hpow _
        _ = _ := (Nat.pow_mul 2 (b+1) s.incidences.length).symm
    exact h.trans ((Nat.add_le_add_left h1 1).trans (by
      unfold factorExponent
      simpa only [Nat.add_comm 1 ((b+1)*s.incidences.length)] using
        one_add_pow_two_le ((b+1)*s.incidences.length)))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    have ht' : t ∈ sel := (List.mem_filter.mp ht).1
    have hpos : 1 ≤ s.incidences.length := by
      have hne : sel ≠ [] := by intro h; simp [h] at ht'
      have hlen : 1 ≤ sel.length := by cases h : sel with
        | nil => exact False.elim (hne h)
        | cons a as => simp
      omega
    have hb : b ≤ factorExponent s b := by
      have h := Nat.mul_le_mul_left (b+1) hpos
      unfold factorExponent
      simp only [Nat.mul_one] at h
      omega
    exact (hL t.1 (zip_mem_left _ _ t ht') true).trans
      (Nat.pow_le_pow_right (by decide) hb)

/-- One complete cluster sum has the reserved mass bound, whether or
not it is zero after local checks and signed cancellation. -/
theorem cluster_mass (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (mask : Mask) (b : Nat)
    (hL : ∀ x : Nat → Bool, ∀ i ∈ s.incidences, ∀ remote,
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ 2^b) :
    coefficientMass (schemeClusterSum s eta gamma axis color (s.incidences.zip mask)) ≤
      2^(colorExponent s b) := by
  let F := s.predicates.length+s.incidences.length
  let Q := factorExponent s b
  have hB (x : Nat → Bool) :
      coefficientMass (product s.width (clusterFactors s eta axis color (s.incidences.zip mask) x)) ≤
        2^(Q*F) := by
    let fs := clusterFactors s eta axis color (s.incidences.zip mask) x
    have hn := clusterFactors_length_le s eta axis color mask x
    calc
      _ ≤ (fs.map coefficientMass).prod := coefficientMass_product _ _
      _ ≤ (2^Q)^fs.length := prod_le_pow _ _ _ (fun p hp => factor_mass s eta axis color mask x b (hL x) p hp)
      _ ≤ (2^Q)^F := Nat.pow_le_pow_right (Nat.two_pow_pos Q) hn
      _ = _ := (Nat.pow_mul 2 Q F).symm
  have h := schemeClusterSum_mass s eta gamma axis color (s.incidences.zip mask)
    (2^(Q*F)) hB
  have hv : ((List.range s.variables.length).filter
      (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length ≤ s.variables.length := by
    simpa using List.length_filter_le _ (List.range s.variables.length)
  calc
    _ ≤ 2^((List.range s.variables.length).filter
        (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length * 2^(Q*F) := h
    _ ≤ 2^s.variables.length*2^(Q*F) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)
    _ = _ := (Nat.pow_add 2 s.variables.length (Q*F)).symm

/-- Scheduled inner factor lists: actual degree, no duplicate physical
keys, list length and absolute mass per factor, with no abstract
decoder-size assumption. -/
theorem scheduled_inner_factors (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta : List Int) (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (x : Nat → Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    let b := 3*universalK (4*r)+1
    fs.length ≤ s.predicates.length+s.incidences.length ∧
      ∀ p ∈ fs, KeysWithin (BoundedKey s.width (s.width*scheduledCap 1 r r N)) p ∧
        (keys p).Nodup ∧ coefficientMass p ≤ 2^(factorExponent s b) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  have hs := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  refine ⟨clusterFactors_length_le s (s.unpack eta) axis color mask x,?_⟩
  intro p hp
  have h := clusterFactors_support_of_valid s hs (s.unpack eta) axis color mask x p hp
  exact ⟨h.1,h.2,factor_mass s (s.unpack eta) axis color mask x _ (fun i hi remote =>
    scheduled_enumerated_linear_mass 1 r r N f (by omega) hv eta he i hi axis remote x) p hp⟩

/-- Scheduled outer factor list: the actual cluster sums, not their
filtered or signed scalar readouts. -/
theorem scheduled_outer_factors (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (mask : Mask) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := (List.range s.colors).map fun color =>
      schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
    let b := 3*universalK (4*r)+1
    fs.length = s.colors ∧
      ∀ p ∈ fs, KeysWithin (BoundedKey s.width
          ((s.predicates.length+s.incidences.length)*(s.width*scheduledCap 1 r r N))) p ∧
        (keys p).Nodup ∧ coefficientMass p ≤ 2^(colorExponent s b) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  have hs := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  refine ⟨by simp,?_⟩
  intro p hp
  obtain ⟨color,_,rfl⟩ := List.mem_map.mp hp
  have h := PreparedBatchProduction.clusterSum_support s hs (s.unpack eta) (s.unpack gamma) axis color mask
  exact ⟨h.1,h.2,cluster_mass s (s.unpack eta) (s.unpack gamma) axis color mask _
    (fun x i hi remote => scheduled_enumerated_linear_mass 1 r r N f (by omega) hv eta he i hi axis remote x)⟩

/-- Rectangular support for every intermediate inner and outer product.
This bounds the full intermediate producer universe rather than
only the final filtered support. -/
def producerDegree (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  r*(4*(N+f.length+1)*((2*universalK (4*r))*(3*(N+f.length+1))))

/-- One mathematical dimension majorant, independent of a reference
producer's structural cost: the complete intermediate key rectangle
and a polynomial allowance for the numeric dimensions. -/
def producerDimension (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
  (producerDegree r N f+1)^(2*universalK (4*r))+
    2000*(N+f.length+universalK (4*r)+r+2)^5

/-- A shared polynomial degree bound for both finite and uniform
resource certificates. -/
theorem producerDegree_le (r N : Nat) (f : GIR.CNF.Formula) :
    producerDegree r N f ≤ 24*(N+f.length+universalK (4*r)+r+2)^4 := by
  let X := N+f.length+1
  let k := universalK (4*r)
  let Y := N+f.length+k+r+2
  have hX : X ≤ Y := by dsimp [X,Y]; omega
  have hk : k ≤ Y := by dsimp [Y]; omega
  have hr : r ≤ Y := by dsimp [Y]; omega
  change r*(4*X*(2*k*(3*X))) ≤ 24*Y^4
  calc
    _ ≤ Y*(4*Y*(2*Y*(3*Y))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- All four independent dimensions needed by the coarse pair and
multiplication allowances; the two nested factor lists reserve their
degree and mass within this same envelope. -/
theorem producer_dimensions (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let cap := scheduledCap 1 r r N
    let F := s.predicates.length+s.incidences.length
    let G := producerDegree r N f
    let M := producerDimension r N f
    let b := 3*universalK (4*r)+1
    s.width ≤ M ∧ upperExponent G ≤ M ∧
      scheduledBucketExponent 1 r r N f ≤ M ∧
      (G+1)^s.width ≤ M ∧
      F ≤ M ∧ s.colors ≤ M ∧
      F*(s.width*cap) ≤ G ∧ s.colors*(F*(s.width*cap)) ≤ G ∧
      F*factorExponent s b ≤ scheduledBucketExponent 1 r r N f ∧
      s.colors*colorExponent s b ≤ scheduledBucketExponent 1 r r N f := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  let k := universalK (4*r)
  let X := N+f.length+1
  let Y := N+f.length+k+r+2
  let G := producerDegree r N f
  let M := producerDimension r N f
  let F := s.predicates.length+s.incidences.length
  let cap := scheduledCap 1 r r N
  let b := 3*k+1
  let B := scheduledBucketExponent 1 r r N f
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hs' := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  have hw : s.width = 2*k := by
    change 2*(scheduledPrepared 1 r r N f).placement.k = 2*k
    rw [hs.dimensions.2]
  have hcolors : s.colors = r := hs.dimensions.1
  have hN : s.variables.length = N := hs'.dimensions.1
  have hpred : s.predicates.length = f.length := hs'.dimensions.2
  have hi : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hF : F ≤ 4*X := by dsimp only [F,X]; omega
  have hcap : cap ≤ 3*N := by
    unfold cap scheduledCap
    split
    · omega
    · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
  have hcap' : cap ≤ 3*X := by dsimp only [X]; omega
  have hG : s.colors*(F*(s.width*cap)) ≤ G := by
    rw [hcolors,hw]
    unfold G producerDegree
    change r*(F*(2*k*cap)) ≤ r*(4*X*(2*k*(3*X)))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hF (Nat.mul_le_mul_left _ hcap'))
  have hinner : F*(s.width*cap) ≤ G := by
    apply Nat.le_trans _ hG
    rw [hcolors]
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (F*(s.width*cap)) (show 1 ≤ r by omega)
  have hsupport : (G+1)^s.width ≤ M := by
    rw [hw]
    change (G+1)^(2*k) ≤ (G+1)^(2*k)+2000*Y^5
    exact Nat.le_add_right _ _
  have hy : 0 < Y := by dsimp [Y]; omega
  have hY1 : Y ≤ Y^5 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hy (by decide : 1 ≤ 5)
  have hY4 : Y^4 ≤ Y^5 := Nat.pow_le_pow_right hy (by decide)
  have hp5 : 1 ≤ Y^5 := Nat.one_le_pow _ _ hy
  have hX : X ≤ Y := by dsimp [X,Y]; omega
  have hR : r ≤ Y := by dsimp [Y]; omega
  have hGnum : G ≤ 24*Y^4 := producerDegree_le r N f
  have hlog := CoarseStreamEnvelope.upperExponent_le_succ G
  have hpow := Nat.mul_le_mul_left 24 hY4
  have hnum := CoarseStreamEnvelope.numeric_dimensions_le N r f hr hv
  change (upperExponent cap+1)+s.width+coordinateWidth 1 r r N f+(B+1) ≤ 1000*Y^5 at hnum
  have hM : M = (G+1)^(2*k)+2000*Y^5 := rfl
  have hcon : s.colors*colorExponent s b ≤ B := by
    change s.colors*colorExponent s b ≤
      2*upperExponent ((s.domains.map List.length).prod)+
        upperExponent (maskLeafCount s.incidences.length cap)+upperExponent s.width+
        scheduledContractionExponent 1 r r N f
    have he : s.colors*colorExponent s b = scheduledContractionExponent 1 r r N f := by
      rfl
    rw [he]
    omega
  have hmass : F*factorExponent s b ≤ B := by
    have hh : F*factorExponent s b ≤ colorExponent s b := by
      unfold F colorExponent
      rw [Nat.mul_comm (s.predicates.length+s.incidences.length)]
      omega
    have hc : colorExponent s b ≤ s.colors*colorExponent s b := by
      rw [hcolors]
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (colorExponent s b) (show 1 ≤ r by omega)
    exact hh.trans (hc.trans hcon)
  change s.width ≤ M ∧ upperExponent G ≤ M ∧ B ≤ M ∧
    (G+1)^s.width ≤ M ∧ F ≤ M ∧ s.colors ≤ M ∧
    F*(s.width*cap) ≤ G ∧ s.colors*(F*(s.width*cap)) ≤ G ∧
    F*factorExponent s b ≤ B ∧ s.colors*colorExponent s b ≤ B
  have hFnum : F ≤ 4*Y := hF.trans (Nat.mul_le_mul_left 4 hX)
  exact ⟨by omega,by omega,by omega,hsupport,by omega,by omega,hinner,hG,hmass,hcon⟩

/-- The same intermediate key rectangle has a uniform sublinear
binary exponent, with no appeal to the reference producer's overhead. -/
theorem uniform_producer_support (C : Nat) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, f.length ≤ 2*N+1 →
        (producerDegree (scheduleRate n) N f+1)^(2*scheduleWidth n) ≤ 2^(H n) := by
  let U := upperExponent (3*C+5124)
  let D := 10240*(5+4*(U+30))
  refine ⟨fun n => D*(scheduleScale n)^15*((n+2).log2+1),
    logarithmic_support_sublinear D 15,?_⟩
  intro n N hN f hf
  let k := scheduleWidth n
  let r := scheduleRate n
  let Y := N+f.length+k+r+2
  let P := (n+2).log2+1
  let E := 5+4*(U+15*(P+1))
  let G := producerDegree r N f
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hNpow : n+2 ≤ 2^P := le_two_pow_upperExponent (n+2)
  have hXpow : n+3 ≤ 2^(P+1) := by
    rw [Nat.pow_succ]
    omega
  have hY := UniformCount.terminal_dimension_polynomial C n N f.length hN hf
  change Y ≤ (3*C+5124)*(n+3)^15 at hY
  have hYpow : Y ≤ 2^(U+15*(P+1)) := by
    calc
      _ ≤ (3*C+5124)*(2^(P+1))^15 :=
        hY.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXpow _))
      _ ≤ 2^U*(2^(P+1))^15 :=
        Nat.mul_le_mul_right _ (le_two_pow_upperExponent _)
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (P+1) 15]
  have hG : G ≤ 24*Y^4 := producerDegree_le r N f
  have hYpos : 0 < Y := by dsimp [Y]; omega
  have hY4 : 1 ≤ Y^4 := Nat.one_le_pow _ _ hYpos
  have hG1 : G+1 ≤ 25*Y^4 := by omega
  have hbase : G+1 ≤ 2^E := by
    calc
      _ ≤ 25*Y^4 := hG1
      _ ≤ 2^5*(2^(U+15*(P+1)))^4 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hYpow _)
      _ = _ := by
        unfold E
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (U+15*(P+1)) 4]
  have hUP : U ≤ U*P := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left U hP
  have hE : E ≤ (5+4*(U+30))*P := by
    calc
      E ≤ 5*P+4*(U*P+30*P) := by unfold E; omega
      _ = _ := by ring
  have hw : 2*k ≤ 10240*(scheduleScale n)^15 := by
    have h := scheduleWidth_le n
    change k ≤ 5120*(scheduleScale n)^15 at h
    omega
  have hExp : (2*k)*E ≤ D*(scheduleScale n)^15*P := by
    calc
      _ ≤ (10240*(scheduleScale n)^15)*((5+4*(U+30))*P) :=
        Nat.mul_le_mul hw hE
      _ = _ := by unfold D; ring
  change (G+1)^(2*k) ≤ 2^(D*(scheduleScale n)^15*P)
  calc
    _ ≤ (2^E)^(2*k) := Nat.pow_le_pow_left hbase _
    _ = 2^((2*k)*E) := by rw [← Nat.pow_mul, Nat.mul_comm E (2*k)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

/-- The full intermediate producer resource envelope is uniform on all
reduced terminals. The polynomial degree and public bound are unchanged;
the exponent only charges the actual rectangular support. -/
theorem uniform_producerDimension (C : Nat) :
    ∃ K : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, f.length ≤ 2*N+1 →
        producerDimension (scheduleRate n) N f ≤ K*(n+3)^75*2^(H n) := by
  obtain ⟨H,hH,h⟩ := uniform_producer_support C
  let A := 2000*(3*C+5124)^5
  refine ⟨A+1,H,hH,?_⟩
  intro n N hN f hf
  let Y := N+f.length+scheduleWidth n+scheduleRate n+2
  let X := n+3
  have hY : Y ≤ (3*C+5124)*X^15 :=
    UniformCount.terminal_dimension_polynomial C n N f.length hN hf
  have hp : 2000*Y^5 ≤ A*X^75 := by
    calc
      _ ≤ 2000*((3*C+5124)*X^15)^5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY 5)
      _ = _ := by unfold A; rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
  have hE : 1 ≤ 2^(H n) := Nat.two_pow_pos _
  have hX : 1 ≤ X^75 := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hp' : 2000*Y^5 ≤ A*X^75*2^(H n) := hp.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (A*X^75) hE)
  have hO := h n N hN f hf
  change (producerDegree (scheduleRate n) N f+1)^(2*scheduleWidth n)+2000*Y^5 ≤
    (A+1)*X^75*2^(H n)
  calc
    _ ≤ 2^(H n)+A*X^75*2^(H n) := Nat.add_le_add hO hp'
    _ ≤ X^75*2^(H n)+A*X^75*2^(H n) := by
      apply Nat.add_le_add_right
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^(H n)) hX
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_comm]

#print axioms producerDegree_le
#print axioms uniform_producer_support
#print axioms producer_dimensions
#print axioms uniform_producerDimension
#print axioms factor_mass
#print axioms cluster_mass
#print axioms scheduled_inner_factors
#print axioms scheduled_outer_factors
end GIR.Complexity.Mathematical.ProducerResources
