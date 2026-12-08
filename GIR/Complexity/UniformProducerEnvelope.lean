import GIR.Complexity.PreparedBatchProduction
import GIR.Complexity.UniformTerminalDensity
import Mathlib.Tactic

/-! Factor the actual source receipt into a geographic assignment rate
and a support/decoder overhead. Structural visits only, not machine time.
The separation is exact enough to avoid redoing individual visit proofs. -/
namespace GIR.Complexity.UniformProducerEnvelope
open GIR.Counting GIR.Embedding GIR.RobustRetrieval GIR.Reduction
open PreparedBatchProduction ScheduledBatchVolume
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def clusterBound (a b g n : Nat) : Nat :=
  n/g+schemeSlack g (universalK (4*b))

/-- The non-assignment overhead, including the outer contraction and
emission. All terms are taken from the existing structural budget. -/
def batchFactor (a b g n : Nat) (f : Formula) : Nat :=
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := clusterBound a b g n
  let F := s.predicates.length+s.incidences.length
  let K := (F*(s.width*cap)+1)^s.width
  s.colors*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+
    (K+2)*K+2+scheduledClusterExtraBudget a b g n f (fullEnvelopeMask p))+
    outerProductVisits s cap+s.colors+outerSupport s cap+1

theorem batchVisitEnvelope_factored (a b g n : Nat) (f : Formula) :
    batchVisitEnvelope a b g n f ≤
      batchFactor a b g n f * 2^(clusterBound a b g n) := by
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := clusterBound a b g n
  let F := s.predicates.length+s.incidences.length
  let K := (F*(s.width*cap)+1)^s.width
  let D := (((K+2)*K+1)*K+1)*F+(K+2)*K+2+
    scheduledClusterExtraBudget a b g n f (fullEnvelopeMask p)
  let O := outerProductVisits s cap+s.colors+outerSupport s cap+1
  have hpow : 1 ≤ 2^B := by have h := Nat.two_pow_pos B; omega
  have ho : O ≤ O*2^B := by
    simpa using Nat.mul_le_mul_left O hpow
  change s.colors*((2*B+1)*2^(B+1)+D*2^B)+
    outerProductVisits s cap+s.colors+outerSupport s cap+1 ≤
      (s.colors*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+
        (K+2)*K+2+scheduledClusterExtraBudget a b g n f (fullEnvelopeMask p))+
        outerProductVisits s cap+s.colors+outerSupport s cap+1)*2^B
  calc
    _ = s.colors*(2*(2*B+1)+D)*2^B+O := by
      rw [Nat.pow_succ]
      unfold D O
      ring
    _ ≤ s.colors*(2*(2*B+1)+D)*2^B+O*2^B :=
      Nat.add_le_add_left ho _
    _ = _ := by unfold D O; ring

theorem actual_receipts_factored (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ((scheduledBatchReceipts a b g n f).map Prod.snd).sum ≤
      batchCount a b g n f * batchFactor a b g n f *
        2^(clusterBound a b g n) := by
  have h := scheduledBatchReceipts_charge a b g n f ha hab hg hv
  change ((scheduledBatchReceipts a b g n f).map Prod.snd).sum ≤
    batchCount a b g n f * batchVisitEnvelope a b g n f at h
  exact h.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (batchVisitEnvelope_factored a b g n f))

/-- Density blow-up is accounted for against the original ambient n,
not against the reduced occurrence variable count N. -/
theorem uniform_cluster_rate (C : Nat) :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
        clusterBound 1 (scheduleRate n) (scheduleRate n) N ≤ E n := by
  refine ⟨fun n => n*(C*(growthScale n)^4*((growthScale n).log2+1))/
    (growthScale n)^5+1+2^(5+51200*(growthScale n)^20),
    sublinearExponent_add (scheduled_principal_sublinear C)
      scheduled_slack_envelope_sublinear, ?_⟩
  intro n N hN
  let s := scheduleScale n
  let r := scheduleRate n
  have hr : 0 < r := by have h := scheduleRate_ge n; omega
  have hlog : 1 ≤ s.log2+1 := by omega
  have hmul : N ≤ n*(C*s^4*(s.log2+1)) := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ (C*s^4*n)*(s.log2+1) := by
        simpa using Nat.mul_le_mul_left (C*s^4*n) hlog
      _ = _ := by ring
  have hdiv : N/r ≤ n*(C*s^4*(s.log2+1))/r :=
    (Nat.le_div_iff_mul_le hr).2 ((Nat.div_mul_le_self N r).trans hmul)
  have hslack := scheduledSlack_le n
  change N/r+schemeSlack r (universalK (4*r)) ≤
    n*(C*s^4*(s.log2+1))/r+1+2^(5+51200*s^20)
  change schemeSlack r (universalK (4*r)) ≤ 2^(5+51200*s^20) at hslack
  omega

/-- Combine the two already available uniform enumeration rates with
one explicitly remaining support/decoder overhead premise. No preloaded
advice or machine transition is asserted by this theorem. -/
theorem uniform_receipts_given_factor (C : Nat) (G : Nat → Nat)
    (hG : SublinearExponent G)
    (A : Nat → Nat → Formula → Nat)
    (hfactor : ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : Formula, validGraph N (f.map (List.map Prod.fst)) = true →
      batchFactor 1 (scheduleRate n) (scheduleRate n) N f ≤ A n N f*2^(G n)) :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        ((scheduledBatchReceipts 1 (scheduleRate n) (scheduleRate n) N f).map Prod.snd).sum ≤
          ((3*N/scheduleRate n+1)*(2*scheduleWidth n))*A n N f*2^(E n) := by
  obtain ⟨J,hJ,hj⟩ := uniform_batch_rate C
  obtain ⟨B,hB,hb⟩ := uniform_cluster_rate C
  refine ⟨fun n => J n+G n+B n,
    sublinearExponent_add (sublinearExponent_add hJ hG) hB, ?_⟩
  intro n N hN f hv
  let r := scheduleRate n
  have hr := schedule_parameters_valid n
  have ht := actual_receipts_factored 1 r r N f hr.1 hr.2.1 hr.2.2 hv
  have h := Nat.mul_le_mul (Nat.mul_le_mul (hj n N hN f hv) (hfactor n N hN f hv))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hb n N hN))
  refine ht.trans (h.trans ?_)
  rw [Nat.pow_add, Nat.pow_add]
  apply Nat.le_of_eq
  ac_rfl

/-- Primitive sizes actually appearing in the non-assignment budget.
The support bases include intermediate products, not only final support. -/
def factorDimensions (a b g n : Nat) (f : Formula) : Nat :=
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := clusterBound a b g n
  let F := s.predicates.length+s.incidences.length
  let E := (p.incidences.zip (fullEnvelopeMask p)).length
  let k := universalK (4*b)
  B+s.colors+F+(F*(s.width*cap)+1)^s.width+outerSupport s cap+
    p.keys.length+(p.blocks.map List.length).sum+p.blocks.length+
    p.placement.predicates.length+E+2^(2*k)+2^(2*p.placement.k)+
    (E+1)^(2*p.placement.k)+databaseSizeRun k

set_option maxHeartbeats 2000000 in
/-- Every non-assignment charge is a fixed polynomial of the explicit
primitive dimensions. In particular no power of the batch count or
assignment count is hidden inside a coefficient of this polynomial. -/
theorem batchFactor_polynomial (a b g n : Nat) (f : Formula) :
    batchFactor a b g n f ≤ 100*(factorDimensions a b g n f+1)^6 := by
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := clusterBound a b g n
  let F := s.predicates.length+s.incidences.length
  let E := (p.incidences.zip (fullEnvelopeMask p)).length
  let k := universalK (4*b)
  let K := (F*(s.width*cap)+1)^s.width
  let O := outerSupport s cap
  let Q := 2^(2*k)
  let R := 2^(2*p.placement.k)
  let U := (E+1)^(2*p.placement.k)
  let T := databaseSizeRun k
  let M := factorDimensions a b g n f
  have hm : M = B+s.colors+F+K+O+p.keys.length+
      (p.blocks.map List.length).sum+p.blocks.length+p.placement.predicates.length+
      E+Q+R+U+T := rfl
  have hB : B ≤ M := by rw [hm]; omega
  have hg : s.colors ≤ M := by rw [hm]; omega
  have hF : F ≤ M := by rw [hm]; omega
  have hK : K ≤ M := by rw [hm]; omega
  have hO : O ≤ M := by rw [hm]; omega
  have hkeys : p.keys.length ≤ M := by rw [hm]; omega
  have hslots : (p.blocks.map List.length).sum ≤ M := by rw [hm]; omega
  have hblocks : p.blocks.length ≤ M := by rw [hm]; omega
  have hpred : p.placement.predicates.length ≤ M := by rw [hm]; omega
  have hE : E ≤ M := by rw [hm]; omega
  have hQ : Q ≤ M := by rw [hm]; omega
  have hR : R ≤ M := by rw [hm]; omega
  have hU : U ≤ M := by rw [hm]; omega
  have hT : T ≤ M := by rw [hm]; omega
  let l := (p.keys.length+2)*Q+1+(R+2)*T
  let v := l+R+(R+2)*R+1
  let c := E+v*E+(((U+2)*U+1)*U+1)*E+U+E+(U+2)*U+1
  let x := 2*p.keys.length*(p.blocks.map List.length).sum+p.blocks.length+
    (p.placement.predicates.length*c+E*l)
  let L := (M+2)*M+1+(M+2)*M
  let V := L+M+(M+2)*M+1
  let C := M+V*M+(((M+2)*M+1)*M+1)*M+M+M+(M+2)*M+1
  let X := 2*M*M+M+(M*C+M*L)
  have hl : l ≤ L := by unfold l L; gcongr
  have hv : v ≤ V := by unfold v V; gcongr
  have hc : c ≤ C := by unfold c C; gcongr
  have hx : x ≤ X := by unfold x X; gcongr
  have hfactor : batchFactor a b g n f =
      s.colors*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+(K+2)*K+2+x)+
        (((O+2)*O+1)*O+1)*s.colors+s.colors+O+1 := by
    unfold batchFactor scheduledClusterExtraBudget clusterFactorVisitBudget
      clauseVisitBudget literalVisitBudget linearVisitBudget outerProductVisits
    simp only [Nat.mul_one] <;> rfl
  rw [hfactor]
  calc
    _ ≤ M*(2*(2*M+1)+(((M+2)*M+1)*M+1)*M+(M+2)*M+2+X)+
        (((M+2)*M+1)*M+1)*M+M+M+1 := by gcongr
    _ ≤ 100*(M+1)^6 := by
      have h : 100*(M+1)^6 =
        (M*(2*(2*M+1)+(((M+2)*M+1)*M+1)*M+(M+2)*M+2+X)+
          (((M+2)*M+1)*M+1)*M+M+M+1) +
          (99*M^6+594*M^5+1486*M^4+1982*M^3+1489*M^2+593*M+99) := by
        unfold X C V L
        ring
      rw [h]
      exact Nat.le_add_right _ _

/-- A normalized terminal has at most one empty clause. Empty clauses
must be treated explicitly: a literal-count bound alone does not bound
the number of rows of an arbitrary validGraph. -/
private theorem nonempty_rows_le (F : List (List α))
    (h : ∀ D ∈ F, D ≠ []) : F.length ≤ (F.map List.length).sum := by
  induction F with
  | nil => simp
  | cons D F ih =>
    have hD : 1 ≤ D.length := by
      cases D with
      | nil => exact False.elim (h [] (by simp) rfl)
      | cons x xs => simp
    have ht := ih (fun E hE => h E (List.mem_cons_of_mem _ hE))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem normalized_rows_le {n : Nat} (F : RawCNF n)
    (hF : (F.map ExecCNF.clauseSet).Nodup) :
    F.length ≤ (F.map List.length).sum+1 := by
  induction F with
  | nil => simp
  | cons D F ih =>
    have h := List.nodup_cons.mp
      (show (ExecCNF.clauseSet D :: F.map ExecCNF.clauseSet).Nodup from hF)
    by_cases hd : D = []
    · subst D
      have ht := nonempty_rows_le F (by
        intro E he he'
        subst E
        exact h.1 (List.mem_map.mpr ⟨[],he,rfl⟩))
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.length_nil]
      omega
    · have hD : 1 ≤ D.length := by
        cases D with
        | nil => exact False.elim (hd rfl)
        | cons x xs => simp
      have ht := ih h.2
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

/-- Bound the actual reduced predicate count by its occurrence dimension.
This also covers n=0 and the retained empty source clause. -/
theorem reduced_terminal_rows_le {n : Nat} (F : RawCNF n)
    (hF : (F.map ExecCNF.clauseSet).Nodup) :
    (GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)).formula.length ≤
      2*(GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)).n+1 := by
  have h := GIR.Reduction.reduce_clause_count_le n (GIR.Sparsification.toGIR F)
  have hm := GIR.Reduction.reduce_variable_count n (GIR.Sparsification.toGIR F)
  have hf := normalized_rows_le F hF
  have hl : (GIR.Sparsification.toGIR F).length = F.length := by
    simp [GIR.Sparsification.toGIR]
  rw [← GIR.Sparsification.toGIR_flatten_length F] at hf
  omega

private theorem nonempty_blocks_le (bs : List (List α))
    (h : ∀ b ∈ bs, b ≠ []) : bs.length ≤ (bs.map List.length).sum := by
  exact nonempty_rows_le bs h

/-- Both branches of scheduled preparation, including the empty direct
block, obey actual physical list-size bounds. -/
theorem prepared_dimensions_le (a b g N : Nat) (f : Formula)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared a b g N f
    p.keys.length ≤ 2^(2*universalK (4*b)) ∧
      (p.blocks.map List.length).sum ≤ 3*N ∧
      p.blocks.length ≤ 3*N+1 := by
  let k := universalK (4*b)
  let rows := f.map (List.map Prod.fst)
  let p := place g k N rows
  have hs : p.slots.length ≤ 3*N := by
    change (place g k N rows).slots.length ≤ 3*N
    rw [place_slots]
    simpa using edges_bound N rows hv
  by_cases h : N < paddingThreshold g k
  · simp [scheduledPrepared,k,h,directPrepared]
  · have hp : scheduledPrepared a b g N f = prepare p (universalD a (4*b)) f := by
      simp [scheduledPrepared,k,p,rows,h]
    rw [hp]
    have hkeys : (hintKeys (2*k) (universalD a (4*b))).length ≤ 2^(2*k) := by
      unfold hintKeys
      exact (List.length_filter_le _ _).trans (by rw [words_length])
    have hsum : ((copies p).map List.length).sum ≤ 3*N := by
      rw [copies_total_length]
      exact hs
    have hblocks := nonempty_blocks_le (copies p) (copies_nonempty p)
    change (hintKeys (2*k) (universalD a (4*b))).length ≤ 2^(2*k) ∧
      ((copies p).map List.length).sum ≤ 3*N ∧ (copies p).length ≤ 3*N+1
    exact ⟨hkeys,hsum,by omega⟩

set_option maxHeartbeats 2000000 in
/-- All non-assignment dimensions are dominated by one deliberately
oversized support universe. The cluster-size slack is kept separate. -/
theorem factorDimensions_le (N r : Nat) (f : Formula)
    (hr : 3 ≤ r)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let k := universalK (4*r)
    let X := N+f.length+k+r+1
    factorDimensions 1 r r N f ≤
      clusterBound 1 r r N + 13*(32*(X+1)^4)^(2*k+1) := by
  dsimp only
  let k := universalK (4*r)
  let X := N+f.length+k+r+1
  let D := 32*(X+1)^4
  let U := D^(2*k+1)
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let cap := scheduledCap 1 r r N
  let F := s.predicates.length+s.incidences.length
  let E := (p.incidences.zip (fullEnvelopeMask p)).length
  have hsch := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hvalid := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  have hprep := prepared_dimensions_le 1 r r N f hv
  change p.keys.length ≤ 2^(2*k) ∧ (p.blocks.map List.length).sum ≤ 3*N ∧
    p.blocks.length ≤ 3*N+1 at hprep
  have hk : p.placement.k = k := hsch.dimensions.2
  have hw : s.width = 2*k := by change 2*p.placement.k = _; rw [hk]
  have hg : s.colors = r := hsch.dimensions.1
  have hp : s.predicates.length = f.length := hvalid.dimensions.2
  have hpred : p.placement.predicates.length = f.length := hp
  have hi : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hi' : p.incidences.length ≤ 3*N := hi
  have he : E ≤ 3*N := by
    change (p.incidences.zip (fullEnvelopeMask p)).length ≤ _
    simpa [fullEnvelopeMask,List.length_zip] using hi'
  have hcap : cap ≤ 3*N := by
    unfold cap scheduledCap
    split
    · omega
    · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
  have hNX : N ≤ X := by dsimp [X]; omega
  have hPX : f.length ≤ X := by dsimp [X]; omega
  have hKX : k ≤ X := by dsimp [X]; omega
  have hRX : r ≤ X := by dsimp [X]; omega
  have hF : F ≤ 4*X := by unfold F; omega
  have hW : s.width ≤ 2*X := by omega
  have hG : s.colors ≤ X := by omega
  have hC : cap ≤ 3*X := by omega
  have hbase : 24*X^4+1 ≤ D := by
    have h : D = (24*X^4+1)+(8*X^4+128*X^3+192*X^2+128*X+31) := by
      unfold D
      ring
    omega
  have hsmall : 4*X+1 ≤ D := by
    have h : D = (4*X+1)+(32*X^4+128*X^3+192*X^2+124*X+31) := by
      unfold D
      ring
    omega
  have htwo : 2 ≤ D := by
    have h : 1 ≤ (X+1)^4 := Nat.pow_pos (by omega)
    unfold D
    omega
  have hDU : D ≤ U := by
    change D ≤ D^(2*k+1)
    calc
      D = D^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ : 2^(2*k) ≤ U := by
    calc
      _ ≤ D^(2*k) := Nat.pow_le_pow_left htwo _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have houter : s.colors*(F*(s.width*cap))+1 ≤ D := by
    calc
      _ ≤ X*((4*X)*((2*X)*(3*X)))+1 := by gcongr
      _ = 24*X^4+1 := by ring
      _ ≤ _ := hbase
  have hgpos : 1 ≤ s.colors := hvalid.colors_pos
  have hinner : F*(s.width*cap)+1 ≤ D := by
    have h := Nat.mul_le_mul_right (F*(s.width*cap)) hgpos
    simp only [Nat.one_mul] at h
    exact (Nat.add_le_add_right h 1).trans houter
  have hK : (F*(s.width*cap)+1)^s.width ≤ U := by
    calc
      _ ≤ D^s.width := Nat.pow_le_pow_left hinner s.width
      _ ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
  have hO : outerSupport s cap ≤ U := by
    change (s.colors*(F*(s.width*cap))+1)^s.width ≤ U
    calc
      _ ≤ D^s.width := Nat.pow_le_pow_left houter s.width
      _ ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
  have hEU : (E+1)^(2*p.placement.k) ≤ U := by
    rw [hk]
    exact (Nat.pow_le_pow_left (show E+1 ≤ D by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hT : databaseSizeRun k ≤ U := (statsRun_bounds (2*k) k).1.trans hQ
  have hkeys := hprep.1.trans hQ
  have hR : 2^(2*p.placement.k) ≤ U := by rw [hk]; exact hQ
  change clusterBound 1 r r N+s.colors+F+(F*(s.width*cap)+1)^s.width+
    outerSupport s cap+p.keys.length+(p.blocks.map List.length).sum+p.blocks.length+
    p.placement.predicates.length+E+2^(2*k)+2^(2*p.placement.k)+
    (E+1)^(2*p.placement.k)+databaseSizeRun k ≤ clusterBound 1 r r N+13*U
  omega

set_option maxHeartbeats 2000000 in
/-- The common support universe has a uniform sublinear exponent once
the actual terminal row bound is applied. -/
theorem uniform_intermediate_support (C : Nat) :
    ∃ G : Nat → Nat, SublinearExponent G ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : Formula, f.length ≤ 2*N+1 →
        let r := scheduleRate n
        let k := scheduleWidth n
        let X := N+f.length+k+r+1
        (32*(X+1)^4)^(2*k+1) ≤ 2^(G n) := by
  let c := 3*C+5124
  let t := upperExponent c
  let A := 10241*(5+4*(t+30))
  refine ⟨fun n => A*(growthScale n)^15*((n+2).log2+1),
    logarithmic_support_sublinear A 15, ?_⟩
  intro n N hN f hf
  let s := scheduleScale n
  let r := scheduleRate n
  let k := scheduleWidth n
  let X := N+f.length+k+r+1
  let P := (n+2).log2+1
  let q := 2^(P+1)
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hq0 : n+2 ≤ 2^P := le_two_pow_upperExponent (n+2)
  have hq : n+3 ≤ q := by
    change n+3 ≤ 2^(P+1)
    rw [Nat.pow_succ]
    omega
  have hs : s ≤ q := by
    have h₁ := Nat.log2_le_self (n+2)
    have h₂ := Nat.log2_le_self ((n+2).log2)
    unfold s scheduleScale
    exact max_le (by omega) (by omega)
  have hn : n ≤ q := by omega
  have hqpos : 0 < q := Nat.two_pow_pos _
  have hq15 : 1 ≤ q^15 := Nat.pow_pos hqpos
  have hN5 : N ≤ C*q^5 := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ C*q^4*q := Nat.mul_le_mul
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 4)) hn
      _ = _ := by ring
  have hN15 : N ≤ C*q^15 :=
    hN5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hqpos (by decide)))
  have hk : k ≤ 5120*s^15 := scheduleWidth_le n
  have hkq : k ≤ 5120*q^15 :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 15))
  have hrq : r ≤ q^15 := by
    change s^5 ≤ q^15
    exact (Nat.pow_le_pow_left hs 5).trans (Nat.pow_le_pow_right hqpos (by decide))
  have hX : X+1 ≤ c*q^15 := by
    have h : c*q^15 = 3*(C*q^15)+5120*q^15+q^15+3*q^15 := by
      unfold c
      ring
    have h3 := Nat.mul_le_mul_left 3 hq15
    simp only [Nat.mul_one] at h3
    dsimp only [X]
    omega
  have hXp : X+1 ≤ 2^((t+30)*P) := by
    calc
      _ ≤ c*q^15 := hX
      _ ≤ 2^t*q^15 := Nat.mul_le_mul_right _ (le_two_pow_upperExponent c)
      _ = 2^(t+(P+1)*15) := by
        change 2^t*(2^(P+1))^15 = _
        rw [show (2 : Nat)^(t+(P+1)*15) = 2^t*(2^(P+1))^15 by
          rw [Nat.pow_add,Nat.pow_mul]]
      _ ≤ 2^((t+30)*P) := Nat.pow_le_pow_right (by decide) (by
        have h := Nat.mul_le_mul_left t hP
        simp only [Nat.mul_one] at h
        rw [Nat.add_mul]
        omega)
  let L := (t+30)*P
  have hD : 32*(X+1)^4 ≤ 2^(5+L*4) := by
    calc
      _ ≤ 32*(2^L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXp 4)
      _ = 2^(5+L*4) := by rw [Nat.pow_add,Nat.pow_mul]; rfl
  have hE : (5+L*4)*(2*k+1) ≤ A*s^15*P := by
    have hspos : 1 ≤ s^15 := Nat.pow_pos (by have := scheduleScale_ge n; omega)
    have hK : 2*k+1 ≤ 10241*s^15 := by omega
    have hL : 5+L*4 ≤ (5+4*(t+30))*P := by
      unfold L
      rw [Nat.add_mul]
      have h := Nat.mul_le_mul_left 5 hP
      simp only [Nat.mul_one] at h
      calc
        _ = 5+(4*(t+30))*P := by ring
        _ ≤ _ := Nat.add_le_add_right h _
    calc
      _ ≤ ((5+4*(t+30))*P)*(10241*s^15) := Nat.mul_le_mul hL hK
      _ = _ := by unfold A; ac_rfl
  change (32*(X+1)^4)^(2*k+1) ≤ 2^(A*s^15*P)
  calc
    _ ≤ (2^(5+L*4))^(2*k+1) := Nat.pow_le_pow_left hD _
    _ = 2^((5+L*4)*(2*k+1)) := by rw [Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hE

private theorem self_le_exp (x : Nat) : x ≤ 2^x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.pow_succ]
    have h := Nat.two_pow_pos x
    omega

set_option maxHeartbeats 2000000 in
/-- The full existing contraction and emission receipt has a uniform
subexponential bound on normalized terminal inputs. This remains a
structural source charge, not a measured machine execution theorem. -/
theorem uniform_terminal_receipt_rate :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n (F : RawCNF n),
      (∀ D ∈ F, D.Nodup) →
      (F.map ExecCNF.clauseSet).Nodup →
      (∀ D ∈ F, D.length ≤ 3) →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      validInput n (GIR.Sparsification.toGIR F) = true →
      let t := GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)
      let r := scheduleRate n
      ((scheduledBatchReceipts 1 r r t.n t.formula).map Prod.snd).sum ≤
        ((3*t.n/r+1)*(2*scheduleWidth n))*(100*15^6)*2^(E n) := by
  obtain ⟨C,hC⟩ := uniform_terminal_density
  obtain ⟨G,hG,hg⟩ := uniform_intermediate_support C
  obtain ⟨B,hB,hb⟩ := uniform_cluster_rate C
  obtain ⟨J,hJ,hj⟩ := uniform_batch_rate C
  have hGB := sublinearExponent_add hG hB
  have h6 : SublinearExponent (fun n => 6*(G n+B n)) := by
    intro q
    obtain ⟨N,hN⟩ := hGB (q*6)
    exact ⟨N,fun n hn => by simpa [Nat.mul_assoc] using hN n hn⟩
  refine ⟨fun n => J n+6*(G n+B n)+B n,
    sublinearExponent_add (sublinearExponent_add hJ h6) hB, ?_⟩
  intro n F hnodup hF hw ht hv
  let t := GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)
  let r := scheduleRate n
  let k := scheduleWidth n
  let X := t.n+t.formula.length+k+r+1
  let e := G n+B n
  have hN := hC n F hnodup hF hw ht
  have hvalid := GIR.Reduction.reduce_validGraph n (GIR.Sparsification.toGIR F) hv
  have hrow := reduced_terminal_rows_le F hF
  have hU := hg n t.n hN t.formula hrow
  change (32*(X+1)^4)^(2*k+1) ≤ 2^(G n) at hU
  have hD := factorDimensions_le t.n r t.formula (scheduleRate_ge n) hvalid
  change factorDimensions 1 r r t.n t.formula ≤
    clusterBound 1 r r t.n+13*(32*(X+1)^4)^(2*k+1) at hD
  have hbound := hb n t.n hN
  have hB' : clusterBound 1 r r t.n ≤ 2^(B n) :=
    hbound.trans (self_le_exp _)
  have h1 : 2^(B n) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have h2 : 2^(G n) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have hp : 1 ≤ 2^e := Nat.two_pow_pos _
  have hM : factorDimensions 1 r r t.n t.formula+1 ≤ 15*2^e := by
    have h := Nat.add_le_add (Nat.add_le_add hB' (Nat.mul_le_mul_left 13 hU))
      (Nat.le_refl 1)
    have h' := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_left 13 h2)) hp
    have h'' : 2^e+13*2^e+2^e = 15*2^e := by omega
    omega
  have hfac : batchFactor 1 r r t.n t.formula ≤ (100*15^6)*2^(6*e) := by
    calc
      batchFactor 1 r r t.n t.formula ≤ 100*(factorDimensions 1 r r t.n t.formula+1)^6 :=
        batchFactor_polynomial 1 r r t.n t.formula
      _ ≤ 100*(15*2^e)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 6)
      _ = _ := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm e 6, ← Nat.mul_assoc]
  have hr := schedule_parameters_valid n
  have hrec := actual_receipts_factored 1 r r t.n t.formula hr.1 hr.2.1 hr.2.2 hvalid
  have hj' := hj n t.n hN t.formula hvalid
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hj' hfac)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hbound)
  refine hrec.trans (hmul.trans ?_)
  rw [Nat.pow_add,Nat.pow_add]
  apply Nat.le_of_eq
  ac_rfl

#print axioms uniform_terminal_receipt_rate
#print axioms uniform_intermediate_support
#print axioms factorDimensions_le
#print axioms prepared_dimensions_le
#print axioms normalized_rows_le
#print axioms reduced_terminal_rows_le
#print axioms batchFactor_polynomial
#print axioms batchVisitEnvelope_factored
#print axioms actual_receipts_factored
#print axioms uniform_cluster_rate
#print axioms uniform_receipts_given_factor
end GIR.Complexity.UniformProducerEnvelope
