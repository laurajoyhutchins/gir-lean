import GIR.Complexity.Mathematical.PowerEnvelope
import GIR.Complexity.Representation.PreparedBatchProduction
import GIR.Complexity.Geography.PreparationStructuralCost
import GIR.Complexity.Asymptotics.UniformBatchRate
import GIR.Results.ExactLeaf
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Mazor--Pass, ECCC TR26-347, Section 4.6 (p. 11).
https://eccc.weizmann.ac.il/report/2026/347/

Fixed parameter mathematical running-time analysis, expressed for the
actual scheduled structural producer. The outer sum is over two advice
choices, a bounded mask and an axis. The inner sum enumerates each color
independently. This module does not assert instruction-level bit time or
pretend that preloaded preparation is free. -/
namespace GIR.Complexity.Mathematical.Section46
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open PreparedBatchProduction ScheduledBatchVolume
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def clusterBound (a b g n : Nat) : Nat :=
  n/g+schemeSlack g (universalK (4*b))

/-- The non-assignment overhead, including the outer contraction and
emission. All terms are taken from the existing structural budget. -/
def batchFactor (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := clusterBound a b g n
  let F := s.predicates.length+s.incidences.length
  let K := (F*(s.width*cap)+1)^s.width
  s.colors*(2*(2*B+1)+(((K+2)*K+1)*K+1)*F+
    (K+2)*K+2+scheduledClusterExtraBudget a b g n f (fullEnvelopeMask p))+
    outerProductVisits s cap+s.colors+outerSupport s cap+1

theorem batchVisitEnvelope_factored (a b g n : Nat) (f : GIR.CNF.Formula) :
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
theorem prepared_dimensions_le (a b g N : Nat) (f : GIR.CNF.Formula)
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
theorem batchFactor_le_overhead (r N : Nat) (f : GIR.CNF.Formula)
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
theorem section46_receipt_bound (r L N : Nat) (f : GIR.CNF.Formula)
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
      ∀ N (f : GIR.CNF.Formula), validGraph N (f.map (List.map Prod.fst)) = true →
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
def preparationVisits (r N : Nat) (f : GIR.CNF.Formula) : Nat :=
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

theorem preparationVisits_le (r N : Nat) (f : GIR.CNF.Formula)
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
  · exact hbase.trans (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)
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
    calc
      _ = ((predicateColorsReceipt r (2*k) rows).2+(placementSlotReceipt r k N rows).2+
        (prepareReceipt (place r k N rows) (universalD 1 (4*r)) f).2)+
        (N+f.length+(edges rows).length+1) := by ac_rfl
      _ ≤ P+(5*X+1) := Nat.add_le_add hsum hbase
      _ = P+5*X+1 := (Nat.add_assoc P (5*X) 1).symm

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
      ∀ N (f : GIR.CNF.Formula), validGraph N (f.map (List.map Prod.fst)) = true →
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

/-- Absorb the axis factor, mask rounding, and measured preparation into
a single explicit non-assignment overhead. -/
def totalOverhead (r X : Nat) : Nat :=
  preparationOverhead r X+(3*X+1)*(2*universalK (4*r))*overhead r X

theorem totalOverhead_expr (r X : Nat) :
    totalOverhead r X =
      BudgetExpr.eval (BudgetExpr.totalExpr r (2*universalK (4*r))
        (schemeSlack r (universalK (4*r))) (2^(2*universalK (4*r)))
        (databaseSizeRun (universalK (4*r))) X) := by
  rfl

/-- Actual charged preparation plus production at fixed parameters.
The outer assignment exponent is retained rather than hidden in a
parameter-dependent polynomial constant. -/
theorem totalVisits_le (r L N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hbase : 4*r ≤ 2^L)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    preparationVisits r N f+
      ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
        totalOverhead r (N+f.length+1) *
          2^(schemeSlack r (universalK (4*r))+exponent N r L) := by
  let X := N+f.length+1
  let u := 2*universalK (4*r)
  let S := schemeSlack r (universalK (4*r))
  let E := exponent N r L
  let P := (3*X+1)*u
  have hX : N ≤ X := by dsimp [X]; omega
  have hP : (3*N/r+1)*u ≤ P := by
    have hd := (Nat.div_le_self (3*N) r).trans (Nat.mul_le_mul_left 3 hX)
    exact Nat.mul_le_mul_right u (Nat.add_le_add_right hd 1)
  have hc : ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
      P*overhead r X*2^(S+E) := by
    have h := section46_receipt_bound r L N f hr hbase hv
    change _ ≤ ((3*N/r+1)*u)*overhead r X*2^S*2^E at h
    calc
      _ ≤ ((3*N/r+1)*u)*overhead r X*2^S*2^E := h
      _ ≤ P*overhead r X*2^S*2^E :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP))
      _ = P*overhead r X*2^(S+E) := by rw [Nat.pow_add, Nat.mul_assoc]
  have hp : preparationVisits r N f ≤ preparationOverhead r X*2^(S+E) :=
    (preparationVisits_le r N f hr hv).trans (by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (preparationOverhead r X) (show 1 ≤ 2^(S+E) by have := Nat.two_pow_pos (S+E); omega))
  change _ ≤ (preparationOverhead r X+P*overhead r X)*2^(S+E)
  rw [Nat.add_mul]
  exact Nat.add_le_add hp hc

/-- All setup, mask rounding and polynomial support overheads have a
common uniform subexponential majorant. The power-expression proof
reduces this calculation to core Nat inequalities; no analytic
asymptotics are hidden in an existential degree. -/
theorem uniform_totalOverhead_rate (C : Nat) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, f.length ≤ 2*N+1 →
        totalOverhead (scheduleRate n) (N+f.length+1) ≤ 2^(H n) := by
  refine ⟨fun n => BudgetExpr.uniformCoefficient C*(scheduleScale n)^35*((n+2).log2+1),
    logarithmic_support_sublinear (BudgetExpr.uniformCoefficient C) 35,?_⟩
  intro n N hN f hf
  let s := scheduleScale n
  let r := scheduleRate n
  let k := scheduleWidth n
  let P := (n+2).log2+1
  have hs3 : 3 ≤ s := scheduleScale_ge n
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hn : n+2 ≤ 2^P := le_two_pow_upperExponent (n+2)
  have hsP : s ≤ 2^P := by
    have h := (Nat.log2_le_self ((n+2).log2)).trans (Nat.log2_le_self (n+2))
    have hP2 : 2 ≤ P := by
      have hlog : 1 ≤ (n+2).log2 := (Nat.le_log2 (by omega)).2 (by omega)
      dsimp [P]
      omega
    have h4 : 4 ≤ 2^P := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hP2
    unfold s scheduleScale
    exact max_le (by omega) (h.trans hn)
  rw [totalOverhead_expr]
  exact BudgetExpr.totalExpr_uniform n s r k (schemeSlack r k) (databaseSizeRun k)
    C N f.length P hs3 hP (by omega) hsP rfl (scheduleWidth_le n)
    (scheduledSlack_le n) (statsRun_bounds (2*k) k).1 hN hf

/-- The concrete scheduled geographic producer, including charged setup,
has a single sublinear exponent for all terminals in the density envelope.
The schedule is selected from ambient n, not terminal N. -/
theorem uniform_totalVisits (C : Nat) :
    ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, f.length ≤ 2*N+1 →
        validGraph N (f.map (List.map Prod.fst)) = true →
          let r := scheduleRate n
          preparationVisits r N f+
            ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤ 2^(H n) := by
  obtain ⟨G,hG,hg⟩ := uniform_totalOverhead_rate C
  let J := fun n => n*((23*C)*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1
  let A := fun n => n*(C*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1
  let S := fun n => 2^(5+51200*(scheduleScale n)^20)
  have hJ : SublinearExponent J := scheduled_principal_sublinear (23*C)
  have hA : SublinearExponent A := scheduled_principal_sublinear C
  have hS : SublinearExponent S := scheduled_slack_envelope_sublinear
  refine ⟨fun n => G n+(S n+(J n+A n)),
    sublinearExponent_add hG (sublinearExponent_add hS (sublinearExponent_add hJ hA)),?_⟩
  intro n N hN f hf hv
  let r := scheduleRate n
  let s := scheduleScale n
  let k := scheduleWidth n
  have hbatch : batchRateExponent N r (scheduleLogFactor n) ≤ J n :=
    batchRateExponent_uniform_le n N C hN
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
  have hE : schemeSlack r k+exponent N r (scheduleLogFactor n) ≤
      S n+(J n+A n) := by
    unfold exponent
    exact Nat.add_le_add hslack (Nat.add_le_add hbatch hcluster)
  have h := totalVisits_le r (scheduleLogFactor n) N f
    (scheduleRate_ge n) (schedule_mask_base_le n) hv
  change preparationVisits r N f+
    ((scheduledBatchReceipts 1 r r N f).map Prod.snd).sum ≤
      2^(G n+(S n+(J n+A n)))
  calc
    _ ≤ totalOverhead r (N+f.length+1)*2^(schemeSlack r k+exponent N r (scheduleLogFactor n)) := h
    _ ≤ 2^(G n)*2^(S n+(J n+A n)) :=
      Nat.mul_le_mul (hg n N hN f hf) (Nat.pow_le_pow_right (by decide) hE)
    _ = 2^(G n+(S n+(J n+A n))) := (Nat.pow_add 2 (G n) (S n+(J n+A n))).symm

#print axioms totalOverhead_expr
#print axioms totalVisits_le
#print axioms uniform_totalOverhead_rate
#print axioms uniform_totalVisits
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
