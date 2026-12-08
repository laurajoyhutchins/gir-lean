import GIR.Complexity.PreparedBatchProduction
import GIR.Complexity.PrepareReceipt
import GIR.Complexity.UniformBatchRate
import GIR.Results.ExactLeaf
import Mathlib.Tactic

/-! Mazor--Pass, ECCC TR26-347, Section 4.6 (p. 11).
https://eccc.weizmann.ac.il/report/2026/347/

Fixed parameter mathematical running-time analysis, expressed for the
actual scheduled structural producer. The outer sum is over two advice
choices, a bounded mask and an axis. The inner sum enumerates each color
independently. This module does not assert instruction-level bit time or
pretend that preloaded preparation is free. -/
namespace GIR.Complexity.Mathematical.Section46
open GIR.Counting GIR.Embedding GIR.RobustRetrieval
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


/-- Section 4.6's exponent at delta = 1/r and g = r, with explicit
integer rounding and the conservative binary entropy base 4*r. -/
def exponent (N r L : Nat) : Nat :=
  batchRateExponent N r L + N/r

/-- An explicit polynomial bound on the non-assignment part, with degree
depending only on the fixed geographic parameter. The polynomial uses
the actual intermediate rectangular support, not the final cancelled
support. -/
def overhead (r X : Nat) : Nat :=
  let k := universalK (4*r)
  let u := 2*k
  let B := X+schemeSlack r k
  let F := 4*X
  let K := (F*(u*(3*X))+1)^u
  let O := (r*(F*(u*(3*X)))+1)^u
  let Q := 2^u
  let E := 3*X
  let U := (E+1)^u
  let l := (Q+2)*Q+1+(Q+2)*databaseSizeRun k
  let v := l+Q+(Q+2)*Q+1
  let c := E+v*E+(((U+2)*U+1)*U+1)*E+U+E+(U+2)*U+1
  let extra := 2*Q*(3*X)+(3*X+1)+(X*c+E*l)
  r*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+
    (K+2)*K+2+extra)+(((O+2)*O+1)*O+1)*r+r+O+1

set_option maxHeartbeats 2000000 in
theorem batchFactor_le_overhead (r N : Nat) (f : Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    batchFactor 1 r r N f ≤ overhead r (N+f.length+1) := by
  let p := scheduledPrepared 1 r r N f
  let s := preparedView p
  let k := universalK (4*r)
  let u := 2*k
  let X := N+f.length+1
  let cap := scheduledCap 1 r r N
  let E := (p.incidences.zip (fullEnvelopeMask p)).length
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hv' := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  have hk : p.placement.k = k := hs.dimensions.2
  have hw : s.width = u := by change 2*p.placement.k = 2*k; rw [hk]
  have hg : s.colors = r := hs.dimensions.1
  have hp : s.predicates.length = f.length := hv'.dimensions.2
  have hpred : p.placement.predicates.length = f.length := hp
  have hi : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hi' : p.incidences.length ≤ 3*N := hi
  have hE : E ≤ 3*X := by
    have he : E ≤ 3*N := by
      change (p.incidences.zip (fullEnvelopeMask p)).length ≤ _
      simpa [fullEnvelopeMask,List.length_zip] using hi'
    dsimp [X]
    omega
  have hprep := prepared_dimensions_le 1 r r N f hv
  change p.keys.length ≤ 2^u ∧ (p.blocks.map List.length).sum ≤ 3*N ∧
    p.blocks.length ≤ 3*N+1 at hprep
  have hN : N ≤ X := by dsimp [X]; omega
  have hf : f.length ≤ X := by dsimp [X]; omega
  have hB : clusterBound 1 r r N ≤ X+schemeSlack r k := by
    unfold clusterBound
    exact Nat.add_le_add_right ((Nat.div_le_self N r).trans hN) _
  have hC : cap ≤ 3*X := by
    have h : cap ≤ 3*N := by
      unfold cap scheduledCap
      split
      · omega
      · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
    omega
  have hF : s.predicates.length+s.incidences.length ≤ 4*X := by omega
  have hslots : (p.blocks.map List.length).sum ≤ 3*X := by omega
  have hblocks : p.blocks.length ≤ 3*X+1 := by omega
  have hrow : p.placement.predicates.length ≤ X := by omega
  -- Make the paper's polynomial overhead explicit by expanding only the
  -- numeric budgets, not the algorithm or its semantic output.
  unfold batchFactor overhead
  -- The actual expression is kept through local definitions so that
  -- monotonicity does not need arithmetic normalization of the producer.
  simp only [scheduledClusterExtraBudget,clusterFactorVisitBudget,
    clauseVisitBudget,literalVisitBudget,linearVisitBudget,outerProductVisits,
    outerSupport,Nat.mul_one]
  rw [show (scheduledPrepared 1 r r N f).placement.k = k from hk]
  -- Rewrite the fixed dimensions before applying monotonicity.
  simp only [show (preparedView (scheduledPrepared 1 r r N f)).width = u from hw,
    show (preparedView (scheduledPrepared 1 r r N f)).colors = r from hg]
  gcongr <;> first
    | exact hB
    | exact hF
    | exact hC
    | exact hprep.1
    | exact hslots
    | exact hblocks
    | exact hrow
    | exact hE

/-- A polynomial majorant uses a single fixed natural coefficient and
degree; neither is permitted to depend on input size. -/
def PolynomiallyBounded (F : Nat → Nat) : Prop :=
  ∃ C d : Nat, ∀ X, F X ≤ C*(X+1)^d

namespace PolynomiallyBounded

theorem constant (c : Nat) : PolynomiallyBounded (fun _ => c) :=
  ⟨c,0,by intro X; simp⟩

theorem identity : PolynomiallyBounded (fun X => X) :=
  ⟨1,1,by intro X; simp⟩

theorem add {F G : Nat → Nat} (hF : PolynomiallyBounded F)
    (hG : PolynomiallyBounded G) : PolynomiallyBounded (fun X => F X+G X) := by
  obtain ⟨C,d,hc⟩ := hF
  obtain ⟨D,e,hd⟩ := hG
  refine ⟨C+D,d+e,fun X => ?_⟩
  have hp : 0 < X+1 := by omega
  have h1 : (X+1)^d ≤ (X+1)^(d+e) := Nat.pow_le_pow_right hp (by omega)
  have h2 : (X+1)^e ≤ (X+1)^(d+e) := Nat.pow_le_pow_right hp (by omega)
  calc
    _ ≤ C*(X+1)^d+D*(X+1)^e := Nat.add_le_add (hc X) (hd X)
    _ ≤ C*(X+1)^(d+e)+D*(X+1)^(d+e) :=
      Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left D h2)
    _ = _ := by rw [Nat.add_mul]

theorem mul {F G : Nat → Nat} (hF : PolynomiallyBounded F)
    (hG : PolynomiallyBounded G) : PolynomiallyBounded (fun X => F X*G X) := by
  obtain ⟨C,d,hc⟩ := hF
  obtain ⟨D,e,hd⟩ := hG
  refine ⟨C*D,d+e,fun X => ?_⟩
  calc
    _ ≤ (C*(X+1)^d)*(D*(X+1)^e) := Nat.mul_le_mul (hc X) (hd X)
    _ = _ := by rw [Nat.pow_add]; ac_rfl

theorem pow {F : Nat → Nat} (hF : PolynomiallyBounded F) (e : Nat) :
    PolynomiallyBounded (fun X => (F X)^e) := by
  obtain ⟨C,d,hc⟩ := hF
  refine ⟨C^e,d*e,fun X => ?_⟩
  calc
    _ ≤ (C*(X+1)^d)^e := Nat.pow_le_pow_left (hc X) e
    _ = _ := by rw [Nat.mul_pow,Nat.pow_mul]

end PolynomiallyBounded

set_option maxHeartbeats 2000000 in
theorem overhead_polynomial (r : Nat) : PolynomiallyBounded (overhead r) := by
  unfold overhead
  dsimp only
  repeat first
    | exact PolynomiallyBounded.identity
    | apply PolynomiallyBounded.constant
    | apply PolynomiallyBounded.add
    | apply PolynomiallyBounded.mul
    | apply PolynomiallyBounded.pow

/-- The paper's product of outer enumeration and independent cluster
enumeration, on the actual source receipt. Padding is an explicit
parameter-only constant in this fixed-parameter theorem. -/
theorem section46_receipt_bound (r L N : Nat) (f : Formula)
    (hr : 3 ≤ r) (hbase : 4*r ≤ 2^L)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
      ((3*N/r+1)*(2*universalK (4*r))) * overhead r (N+f.length+1) *
        2^(schemeSlack r (universalK (4*r))) * 2^(exponent N r L) := by
  let P := (3*N/r+1)*(2*universalK (4*r))
  let H := overhead r (N+f.length+1)
  let B := schemeSlack r (universalK (4*r))
  have h := scheduledBatchReceipts_charge 1 r r N f (by decide) (by omega) (by omega) hv
  change ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
    batchCount 1 r r N f*batchVisitEnvelope 1 r r N f at h
  have hf := (batchVisitEnvelope_factored 1 r r N f).trans
    (Nat.mul_le_mul_right (2^(clusterBound 1 r r N)) (batchFactor_le_overhead r N f hr hv))
  have hj := scheduled_batch_integer_rate N r L f hr hbase hv
  calc
    _ ≤ batchCount 1 r r N f*batchVisitEnvelope 1 r r N f := h
    _ ≤ (P*2^(batchRateExponent N r L))*(H*2^(N/r+B)) := Nat.mul_le_mul hj hf
    _ = P*H*2^B*2^(exponent N r L) := by
      unfold exponent
      rw [show (2:Nat)^(N/r+B) = 2^(N/r)*2^B by rw [Nat.pow_add],
        show (2:Nat)^(batchRateExponent N r L+N/r) = 2^(batchRateExponent N r L)*2^(N/r) by rw [Nat.pow_add]]
      ac_rfl

/-- The paper's small-delta choice, in exact integer arithmetic. The
extra +1 is the explicit rounding in the mask bound. -/
theorem choose_rate (q : Nat) (hq : 0 < q) :
    ∃ r L : Nat, 3 ≤ r ∧ 4*r ≤ 2^L ∧
      ∀ N, exponent N r L ≤ N/q+1 := by
  obtain ⟨S,hS⟩ := logPolynomial_eventually_le (12*q) 1
  let r := max 3 S
  let L := r.log2+3
  have hr : 3 ≤ r := Nat.le_max_left _ _
  have hs := hS r (Nat.le_max_right _ _)
  rw [Nat.pow_one] at hs
  have hL : q*(3+3*L) ≤ r := by
    have hsmall : 3+3*L ≤ 12*(r.log2+1) := by unfold L; omega
    calc
      _ ≤ q*(12*(r.log2+1)) := Nat.mul_le_mul_left _ hsmall
      _ = (12*q)*(r.log2+1) := by ac_rfl
      _ ≤ r := hs
  have hbase : 4*r ≤ 2^L := by
    have h := le_two_pow_upperExponent r
    unfold upperExponent at h
    calc
      _ ≤ 4*2^(r.log2+1) := Nat.mul_le_mul_left 4 h
      _ = _ := by
        unfold L
        rw [show r.log2+3 = 2+(r.log2+1) by omega]
        exact (Nat.pow_add 2 2 (r.log2+1)).symm
  refine ⟨r,L,hr,hbase,fun N => ?_⟩
  have h1 := Nat.div_mul_le_self N r
  have h2 := Nat.div_mul_le_self (3*N*L) r
  let A := 3*(N/r)+3*N*L/r
  have hA : A*r ≤ N*(3+3*L) := by
    calc
      _ = 3*((N/r)*r)+(3*N*L/r)*r := by unfold A; ring
      _ ≤ 3*N+3*N*L := Nat.add_le_add (Nat.mul_le_mul_left 3 h1) h2
      _ = _ := by ring
  have hmul : (q*A)*r ≤ N*r := by
    calc
      _ = q*(A*r) := by ac_rfl
      _ ≤ q*(N*(3+3*L)) := Nat.mul_le_mul_left _ hA
      _ = N*(q*(3+3*L)) := by ac_rfl
      _ ≤ N*r := Nat.mul_le_mul_left _ hL
  have hdiv : A ≤ N/q := (Nat.le_div_iff_mul_le hq).2 (by
    have h := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < r)
    simpa only [Nat.mul_comm q A] using h)
  unfold exponent batchRateExponent
  unfold A at hdiv
  omega

/-- Absorb the polynomial mask/coordinate prefactor and parameter-only
padding into fixed constants. This is the source-receipt analogue of
Theorem 1, not a proof of the complete bit-time theorem. -/
theorem section46_arbitrary_rate (q : Nat) (hq : 0 < q) :
    ∃ r C d : Nat, 3 ≤ r ∧
      ∀ N (f : Formula), validGraph N (f.map (List.map Prod.fst)) = true →
        ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
          C*(N+f.length+2)^d*2^(N/q+1) := by
  obtain ⟨r,L,hr,hbase,hE⟩ := choose_rate q hq
  obtain ⟨C,d,hC⟩ := overhead_polynomial r
  let u := 2*universalK (4*r)
  let b := 2^(schemeSlack r (universalK (4*r)))
  refine ⟨r,4*u*C*b,d+1,hr,fun N f hv => ?_⟩
  let X := N+f.length+1
  have hP : (3*N/r+1)*u ≤ 4*u*(X+1) := by
    have h : 3*N/r ≤ 3*N := Nat.div_le_self _ _
    have h' : 3*N/r+1 ≤ 4*(X+1) := by dsimp [X]; omega
    calc
      _ ≤ (4*(X+1))*u := Nat.mul_le_mul_right _ h'
      _ = _ := by ac_rfl
  have hc : overhead r X ≤ C*(X+1)^d := hC X
  have he : 2^(exponent N r L) ≤ 2^(N/q+1) :=
    Nat.pow_le_pow_right (by decide) (hE N)
  calc
    _ ≤ ((3*N/r+1)*u)*overhead r X*b*2^(exponent N r L) :=
      section46_receipt_bound r L N f hr hbase hv
    _ ≤ (4*u*(X+1))*(C*(X+1)^d)*b*2^(N/q+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right b (Nat.mul_le_mul hP hc)) he
    _ = _ := by
      change (4*u*(X+1))*(C*(X+1)^d)*b*2^(N/q+1) =
        (4*u*C*b)*(X+1)^(d+1)*2^(N/q+1)
      rw [show (X+1)^(d+1) = (X+1)^d*(X+1) by rw [Nat.pow_succ]]
      ac_rfl

/-- Charge the two actual placement scan receipts and the preparation
receipt. The direct branch has no geographic placement/copy searches.
This measures those operations, not all allocation or bit operations. -/
def preparationVisits (r N : Nat) (f : Formula) : Nat :=
  let k := universalK (4*r)
  let rows := f.map (List.map Prod.fst)
  if N < paddingThreshold r k then N+f.length+(edges rows).length+1
  else (predicateColorsReceipt r (2*k) rows).2+
    (placementSlotReceipt r k N rows).2+
    (prepareReceipt (place r k N rows) (universalD 1 (4*r)) f).2+
    N+f.length+(edges rows).length+1

def preparationOverhead (r X : Nat) : Nat :=
  let k := universalK (4*r)
  X*X+(3*X)^2+
    ((3*X)*(3*X)+(3*X)*(2^(2*k)*(4*(2*k+1)+1)+1)+3*X+2^(2*k))+
    5*X+1

theorem preparationVisits_le (r N : Nat) (f : Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    preparationVisits r N f ≤ preparationOverhead r (N+f.length+1) := by
  let k := universalK (4*r)
  let rows := f.map (List.map Prod.fst)
  let X := N+f.length+1
  have hN : N ≤ X := by dsimp [X]; omega
  have hF : f.length ≤ X := by dsimp [X]; omega
  have hE : (edges rows).length ≤ 3*N := edges_bound N rows hv
  have hbase : N+f.length+(edges rows).length+1 ≤ 5*X+1 := by omega
  let P := X*X+(3*X)^2+
    ((3*X)*(3*X)+(3*X)*(2^(2*k)*(4*(2*k+1)+1)+1)+3*X+2^(2*k))
  change (if N < paddingThreshold r k then N+f.length+(edges rows).length+1
    else (predicateColorsReceipt r (2*k) rows).2+
      (placementSlotReceipt r k N rows).2+
      (prepareReceipt (place r k N rows) (universalD 1 (4*r)) f).2+
      N+f.length+(edges rows).length+1) ≤ P+5*X+1
  split
  · omega
  · have hp := predicateColorsReceipt_scans r (2*k) rows
    have hp' : (predicateColorsReceipt r (2*k) rows).2 ≤ X*X := by
      apply hp.trans
      have hh : rows.length ≤ X := by simpa [rows] using hF
      exact Nat.mul_le_mul hh hh
    have hs := placementSlotReceipt_admitted_scans r k N rows hv
    have hs' : (placementSlotReceipt r k N rows).2 ≤ (3*X)^2 :=
      hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hN) 2)
    have ht := placed_prepareReceipt_cost r k N (universalD 1 (4*r)) f (by omega) hv
    have ht' : (prepareReceipt (place r k N rows) (universalD 1 (4*r)) f).2 ≤
        (3*X)*(3*X)+(3*X)*(2^(2*k)*(4*(2*k+1)+1)+1)+3*X+2^(2*k) := by
      apply ht.trans
      gcongr
    have hsum : (predicateColorsReceipt r (2*k) rows).2+
      (placementSlotReceipt r k N rows).2+
      (prepareReceipt (place r k N rows) (universalD 1 (4*r)) f).2 ≤ P :=
      Nat.add_le_add (Nat.add_le_add hp' hs') ht'
    omega

theorem preparationOverhead_polynomial (r : Nat) :
    PolynomiallyBounded (preparationOverhead r) := by
  unfold preparationOverhead
  dsimp only
  repeat first
    | exact PolynomiallyBounded.identity
    | apply PolynomiallyBounded.constant
    | apply PolynomiallyBounded.add
    | apply PolynomiallyBounded.mul
    | apply PolynomiallyBounded.pow

/-- Include the measured setup charges in the paper's arbitrary-rate
bound. This remains a theorem about explicitly charged source visits. -/
theorem section46_with_preparation (q : Nat) (hq : 0 < q) :
    ∃ r C d : Nat, 3 ≤ r ∧
      ∀ N (f : Formula), validGraph N (f.map (List.map Prod.fst)) = true →
        preparationVisits r N f+
          ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
          C*(N+f.length+2)^d*2^(N/q+1) := by
  obtain ⟨r,C,d,hr,hc⟩ := section46_arbitrary_rate q hq
  obtain ⟨A,b,ha⟩ := preparationOverhead_polynomial r
  refine ⟨r,A+C,b+d,hr,fun N f hv => ?_⟩
  let X := N+f.length+1
  let E := 2^(N/q+1)
  have hp : 0 < X+1 := by omega
  have he : 1 ≤ E := Nat.two_pow_pos _
  have h1 : preparationVisits r N f ≤ A*(X+1)^(b+d) := by
    calc
      _ ≤ preparationOverhead r X := preparationVisits_le r N f hr hv
      _ ≤ A*(X+1)^b := ha X
      _ ≤ _ := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp (by omega))
  have h2 : ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤ C*(X+1)^(b+d)*E := by
    exact (hc N f hv).trans (Nat.mul_le_mul_right E
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hp (by omega))))
  have h1' : preparationVisits r N f ≤ A*(X+1)^(b+d)*E :=
    h1.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (A*(X+1)^(b+d)) he)
  calc
    _ ≤ A*(X+1)^(b+d)*E+C*(X+1)^(b+d)*E := Nat.add_le_add h1' h2
    _ = _ := by change _ = (A+C)*(X+1)^(b+d)*E; rw [Nat.add_mul,Nat.add_mul]

/-- Power majorants compose without introducing formula-dependent constants.
The base is at least two. Charging one additional exponent for addition
is intentionally much weaker than the paper's optimized estimate. -/
private theorem power_add_bound (Z a b i j : Nat) (hZ : 2 ≤ Z)
    (ha : a ≤ Z^i) (hb : b ≤ Z^j) : a+b ≤ Z^(i+j+1) := by
  have hz : 0 < Z := by omega
  have h1 := ha.trans (Nat.pow_le_pow_right hz (show i ≤ i+j by omega))
  have h2 := hb.trans (Nat.pow_le_pow_right hz (show j ≤ i+j by omega))
  calc
    a+b ≤ Z^(i+j)+Z^(i+j) := Nat.add_le_add h1 h2
    _ = Z^(i+j)*2 := by ring
    _ ≤ Z^(i+j)*Z := Nat.mul_le_mul_left _ hZ
    _ = _ := by rw [Nat.pow_succ]

private theorem power_mul_bound (Z a b i j : Nat)
    (ha : a ≤ Z^i) (hb : b ≤ Z^j) : a*b ≤ Z^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem power_pow_bound (Z a i j : Nat) (ha : a ≤ Z^i) :
    a^j ≤ Z^(i*j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left ha j

set_option maxHeartbeats 2000000 in
/-- Uniform (rather than fixed-parameter) overhead. Every input to the
numeric expression is bounded by the same explicit base; its exponent
is linear in the number of coordinates. This is the needed distinction
between Theorem 1 and the uniformity argument in Remark 9. -/
theorem overhead_uniform_power (r X Z : Nat)
    (hZ : 4 ≤ Z)
    (hX : X ≤ Z)
    (hr : r ≤ Z)
    (hu : 2*universalK (4*r) ≤ Z)
    (hS : schemeSlack r (universalK (4*r)) ≤ Z)
    (hQ : 2^(2*universalK (4*r)) ≤ Z) :
    overhead r X ≤ Z^(3000*(2*universalK (4*r)+1)) := by
  let k := universalK (4*r)
  let u := 2*k
  have hT : databaseSizeRun k ≤ Z :=
    ((statsRun_bounds (2*k) k).1).trans hQ
  let B := X+schemeSlack r k
  let F := 4*X
  let K := (F*(u*(3*X))+1)^u
  let O := (r*(F*(u*(3*X)))+1)^u
  let Q := 2^u
  let E := 3*X
  let U := (E+1)^u
  let l := (Q+2)*Q+1+(Q+2)*databaseSizeRun k
  let v := l+Q+(Q+2)*Q+1
  let c := E+v*E+(((U+2)*U+1)*U+1)*E+U+E+(U+2)*U+1
  let extra := 2*Q*(3*X)+(3*X+1)+(X*c+E*l)
  have hZ2 : 2 ≤ Z := by omega
  have hZpos : 0 < Z := by omega
  have h1 : 1 ≤ Z^1 := by simpa using (show 1 ≤ Z by omega)
  have h2 : 2 ≤ Z^1 := by simpa using hZ2
  have h3 : 3 ≤ Z^1 := by simpa using (show 3 ≤ Z by omega)
  have h4 : 4 ≤ Z^1 := by simpa using hZ
  have hx1 : X ≤ Z^1 := by simpa using hX
  have hr1 : r ≤ Z^1 := by simpa using hr
  have hu1 : u ≤ Z^1 := by simpa [u,k] using hu
  have hs1 : schemeSlack r k ≤ Z^1 := by simpa [k] using hS
  have hq1 : Q ≤ Z^1 := by simpa [Q,u,k] using hQ
  have ht1 : databaseSizeRun k ≤ Z^1 := by simpa using hT
  have hb : B ≤ Z^3 := power_add_bound Z _ _ 1 1 hZ2 hx1 hs1
  have hf : F ≤ Z^2 := power_mul_bound Z _ _ 1 1 h4 hx1
  have he : E ≤ Z^2 := power_mul_bound Z _ _ 1 1 h3 hx1
  have hD : F*(u*(3*X)) ≤ Z^5 :=
    power_mul_bound Z _ _ 2 3 hf (power_mul_bound Z _ _ 1 2 hu1 he)
  have hK : K ≤ Z^(7*u) :=
    power_pow_bound Z _ 7 u (power_add_bound Z _ _ 5 1 hZ2 hD h1)
  have hO : O ≤ Z^(8*u) :=
    power_pow_bound Z _ 8 u (power_add_bound Z _ _ 6 1 hZ2
      (power_mul_bound Z _ _ 1 5 hr1 hD) h1)
  have hU : U ≤ Z^(4*u) :=
    power_pow_bound Z _ 4 u (power_add_bound Z _ _ 2 1 hZ2 he h1)
  have hQ2 : Q+2 ≤ Z^3 := power_add_bound Z _ _ 1 1 hZ2 hq1 h2
  have hl1 : (Q+2)*Q ≤ Z^4 := power_mul_bound Z _ _ 3 1 hQ2 hq1
  have hl : l ≤ Z^11 := power_add_bound Z _ _ 6 4 hZ2
    (power_add_bound Z _ _ 4 1 hZ2 hl1 h1)
    (power_mul_bound Z _ _ 3 1 hQ2 ht1)
  have hv : v ≤ Z^20 := power_add_bound Z _ _ 18 1 hZ2
    (power_add_bound Z _ _ 13 4 hZ2
      (power_add_bound Z _ _ 11 1 hZ2 hl hq1) hl1) h1
  -- Treat all intermediate support dimensions alike. The numerical
  -- constants here are deliberately overestimates.
  let A := 8*u+21
  have hlift (a i : Nat) (ha : a ≤ Z^i) (hi : i ≤ A) : a ≤ Z^A :=
    ha.trans (Nat.pow_le_pow_right hZpos hi)
  have hUa : U ≤ Z^A := hlift _ _ hU (by dsimp [A]; omega)
  have hKa : K ≤ Z^A := hlift _ _ hK (by dsimp [A]; omega)
  have hOa : O ≤ Z^A := hlift _ _ hO (by dsimp [A]; omega)
  have hva : v ≤ Z^A := hlift _ _ hv (by dsimp [A]; omega)
  have hla : l ≤ Z^A := hlift _ _ hl (by dsimp [A]; omega)
  have hea : E ≤ Z^A := hlift _ _ he (by dsimp [A]; omega)
  have hfa : F ≤ Z^A := hlift _ _ hf (by dsimp [A]; omega)
  have hba : B ≤ Z^A := hlift _ _ hb (by dsimp [A]; omega)
  have hxa : X ≤ Z^A := hlift _ _ hx1 (by dsimp [A]; omega)
  have hra : r ≤ Z^A := hlift _ _ hr1 (by dsimp [A]; omega)
  have hqa : Q ≤ Z^A := hlift _ _ hq1 (by dsimp [A]; omega)
  have h1a : 1 ≤ Z^A := hlift _ _ h1 (by dsimp [A]; omega)
  have h2a : 2 ≤ Z^A := hlift _ _ h2 (by dsimp [A]; omega)
  -- Each addition/multiplication contributes at most a fixed multiple of A.
  have hadd {a b i j : Nat} (ha : a ≤ Z^(i*A)) (hb : b ≤ Z^(j*A)) :
      a+b ≤ Z^((i+j+1)*A) := by
    apply (power_add_bound Z _ _ _ _ hZ2 ha hb).trans
    apply Nat.pow_le_pow_right hZpos
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have : 1 ≤ A := by dsimp [A]; omega
    omega
  have hmul {a b i j : Nat} (ha : a ≤ Z^(i*A)) (hb : b ≤ Z^(j*A)) :
      a*b ≤ Z^((i+j)*A) := by
    rw [Nat.add_mul]
    exact power_mul_bound Z _ _ _ _ ha hb
  have hU' : U ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hUa
  have hK' : K ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hKa
  have hO' : O ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hOa
  have hv' : v ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hva
  have hl' : l ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hla
  have he' : E ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hea
  have hf' : F ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hfa
  have hb' : B ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hba
  have hx' : X ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hxa
  have hr' : r ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hra
  have hq' : Q ≤ Z^(1*A) := by simpa only [Nat.one_mul] using hqa
  have h1' : 1 ≤ Z^(1*A) := by simpa only [Nat.one_mul] using h1a
  have h2' : 2 ≤ Z^(1*A) := by simpa only [Nat.one_mul] using h2a
  have cubic {x : Nat} (hx : x ≤ Z^(1*A)) :
      (((x+2)*x+1)*x+1) ≤ Z^(9*A) :=
    hadd (hmul (hadd (hmul (hadd hx h2') hx) h1') hx) h1'
  have hc : c ≤ Z^(26*A) := by
    unfold c
    exact hadd (hadd (hadd (hadd (hadd (hadd he' (hmul hv' he'))
      (hmul (cubic hU') he')) hU') he') (hmul (hadd hU' h2') hU')) h1'
  have hextra : extra ≤ Z^(38*A) := by
    unfold extra
    exact hadd (hadd (hmul (hmul h2' hq') he') (hadd he' h1'))
      (hadd (hmul hx' hc) (hmul he' hl'))
  have hout : overhead r X ≤ Z^(100*A) := by
    change r*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+
      (K+2)*K+2+extra)+(((O+2)*O+1)*O+1)*r+r+O+1 ≤ _
    have h := hadd (hadd (hadd (hadd
      (hmul hr' (hadd (hadd (hadd (hadd (hmul h2' (hadd (hmul h2' hb') h1'))
        (hmul (cubic hK') hf')) (hmul (hadd hK' h2') hK')) h2') hextra))
      (hmul (cubic hO') hr')) hr') hO') h1'
    apply h.trans
    apply Nat.pow_le_pow_right hZpos
    omega
  apply hout.trans
  apply Nat.pow_le_pow_right hZpos
  change 100*A ≤ 3000*(u+1)
  unfold A
  omega

set_option maxHeartbeats 2000000 in
/-- A common explicit uniform base. The ambient variable count selects
the schedule; the reduced terminal size does not select it again. -/
theorem uniform_overhead_rate (C : Nat) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : Formula, f.length ≤ 2*N+1 →
        overhead (scheduleRate n) (N+f.length+1) ≤ 2^(H n) := by
  let D := 60000+upperExponent (3*C+2)+5
  let A := D*3000*10241
  refine ⟨fun n => A*(growthScale n)^35*((n+2).log2+1),
    logarithmic_support_sublinear A 35,?_⟩
  intro n N hN f hf
  let s := scheduleScale n
  let r := scheduleRate n
  let k := scheduleWidth n
  let u := 2*k
  let P := (n+2).log2+1
  let z := D*s^20*P
  let Z := 2^z
  have hs3 : 3 ≤ s := scheduleScale_ge n
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hs20 : 1 ≤ s^20 := Nat.one_le_pow _ _ (by omega)
  have hs15 : 1 ≤ s^15 := Nat.one_le_pow _ _ (by omega)
  have hn : n+2 ≤ 2^P := le_two_pow_upperExponent (n+2)
  have hsP : s ≤ 2^P := by
    have h := Nat.log2_le_self (n+2)
    have h' := Nat.log2_le_self ((n+2).log2)
    have hP2 : 2 ≤ P := by
      have hlog : 1 ≤ (n+2).log2 := (Nat.le_log2 (by omega)).2 (by omega)
      dsimp [P]; omega
    have h4 : 4 ≤ 2^P := Nat.pow_le_pow_right (by decide) hP2
    unfold s scheduleScale
    exact max_le (by omega) (by omega)
  have hnP : n ≤ 2^P := by omega
  have hNp : N ≤ C*(2^P)^5 := by
    calc
      _ ≤ C*s^4*n := hN
      _ ≤ C*(2^P)^4*(2^P) := Nat.mul_le_mul
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsP 4)) hnP
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have hpow : 1 ≤ (2^P)^5 := Nat.one_le_pow _ _ (Nat.two_pow_pos P)
  have hX : N+f.length+1 ≤ (3*C+2)*(2^P)^5 := by
    have h := Nat.mul_le_mul_left 3 hNp
    have h2 := Nat.mul_le_mul_left 2 hpow
    rw [Nat.mul_one] at h2
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hXp : N+f.length+1 ≤ 2^(upperExponent (3*C+2)+P*5) := by
    calc
      _ ≤ (3*C+2)*(2^P)^5 := hX
      _ ≤ 2^(upperExponent (3*C+2))*(2^P)^5 :=
        Nat.mul_le_mul_right _ (le_two_pow_upperExponent (3*C+2))
      _ = _ := by
        rw [show (2:Nat)^(upperExponent (3*C+2)+P*5) =
          2^(upperExponent (3*C+2))*(2^P)^5 by rw [Nat.pow_add,Nat.pow_mul]]
  have hz : 60000*s^20+upperExponent (3*C+2)+5*P ≤ z := by
    have h1 : 60000*s^20 ≤ 60000*s^20*P := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (60000*s^20) hP
    have h2 : upperExponent (3*C+2) ≤ upperExponent (3*C+2)*s^20*P := by
      have h := Nat.mul_le_mul hs20 hP
      simp only [Nat.one_mul] at h
      simpa only [Nat.mul_one,Nat.mul_assoc] using
        Nat.mul_le_mul_left (upperExponent (3*C+2)) h
    have h3 : 5*P ≤ 5*s^20*P := by
      have h := Nat.mul_le_mul_left 5 hs20
      simp only [Nat.mul_one] at h
      exact Nat.mul_le_mul_right P h
    have he : z = 60000*s^20*P+upperExponent (3*C+2)*s^20*P+5*s^20*P := by
      unfold z D
      ring
    omega
  have hk : k ≤ 5120*s^15 := scheduleWidth_le n
  have hu : u ≤ 10240*s^15 := by unfold u; omega
  have hpow15 : s^15 ≤ s^20 := Nat.pow_le_pow_right (by omega) (by decide)
  have huz : u ≤ z := by
    have hh : u ≤ 10240*s^20 := hu.trans (Nat.mul_le_mul_left _ hpow15)
    omega
  have hrz : r ≤ z := by
    have h : r ≤ s^20 := by
      change s^5 ≤ s^20
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hz4 : 2 ≤ z := by omega
  have hZ : 4 ≤ Z := Nat.pow_le_pow_right (by decide) hz4
  have hZr : r ≤ Z := hrz.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hZu : u ≤ Z := huz.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hZQ : 2^u ≤ Z := Nat.pow_le_pow_right (by decide) huz
  have hslack := scheduledSlack_le n
  have hZS : schemeSlack r k ≤ Z := hslack.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hZX : N+f.length+1 ≤ Z := hXp.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h := overhead_uniform_power r (N+f.length+1) Z hZ hZX hZr hZu hZS hZQ
  have hwidth : 3000*(u+1) ≤ 3000*10241*s^15 := by
    have hh : u+1 ≤ 10241*s^15 := by omega
    calc
      _ ≤ 3000*(10241*s^15) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  change overhead r (N+f.length+1) ≤ 2^(A*s^35*P)
  calc
    _ ≤ Z^(3000*(u+1)) := h
    _ ≤ Z^(3000*10241*s^15) := Nat.pow_le_pow_right (Nat.two_pow_pos z) hwidth
    _ = _ := by
      change (2^(D*s^20*P))^(3000*10241*s^15) = _
      rw [← Nat.pow_mul]
      congr 1
      unfold A
      rw [show s^35 = s^20*s^15 by rw [← Nat.pow_add]]
      ac_rfl

#print axioms uniform_overhead_rate
#print axioms overhead_uniform_power
#print axioms preparationVisits_le
#print axioms preparationOverhead_polynomial
#print axioms section46_with_preparation
#print axioms choose_rate
#print axioms section46_arbitrary_rate
#print axioms batchVisitEnvelope_factored
#print axioms prepared_dimensions_le
#print axioms batchFactor_le_overhead
#print axioms overhead_polynomial
#print axioms section46_receipt_bound
end GIR.Complexity.Mathematical.Section46
