import GIR.Complexity.Machine.ScheduledStreamInput
import GIR.Complexity.Composition.UniformTerminalDensity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Coarse polynomial overhead at the actual scheduled stream boundary.

This deliberately spends a common resource allowance on every dimension.
It does not assert that the producer is implemented or that its intermediate
storage is bounded by the final stream. -/
namespace GIR.Complexity.CoarseStreamEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval GIR.SAT.Occurrence GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BatchVolumeArithmetic ScheduledBatchVolume

theorem volume_le (W H L S J M : Nat)
    (hw : W ≤ M) (hh : H ≤ M) (hl : L ≤ M)
    (hs : S ≤ M) (hj : J ≤ M) :
    streamBits W H L S J ≤ 1000*(M+1)^5 := by
  have h : streamBits W H L S J ≤ streamBits M M M M M := by
    unfold streamBits batchPayload termPayload coordinateFrame
    gcongr
  have he : 1000*(M+1)^5 = streamBits M M M M M +
      (1000*M^5+4992*M^4+9984*M^3+9980*M^2+4994*M+999) := by
    unfold streamBits batchPayload termPayload coordinateFrame
    ring
  omega

theorem allowance_le (C W H L S J M : Nat)
    (hc : C ≤ M) (hw : W ≤ M) (hh : H ≤ M)
    (hl : L ≤ M) (hs : S ≤ M) (hj : J ≤ M) :
    streamAllowance C W H L S J ≤ 1000*(M+1)^5 := by
  have h : streamAllowance C W H L S J ≤ streamAllowance M M M M M M := by
    unfold streamAllowance batchAllowance termAllowance batchPayload termPayload coordinateFrame
    gcongr
  have he : 1000*(M+1)^5 = streamAllowance M M M M M M +
      (966*M^5+4808*M^4+9703*M^3+9674*M^2+4961*M+996) := by
    unfold streamAllowance batchAllowance termAllowance batchPayload termPayload coordinateFrame
    ring
  omega

/-- One shared envelope for all six actual scheduled resource dimensions.
No premise about generating a stream is hidden in this definition. -/
def common (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  (upperExponent (scheduledCap a b g n)+1) +
    (preparedView (scheduledPrepared a b g n f)).width +
    coordinateWidth a b g n f +
    (scheduledBucketExponent a b g n f+1) +
    supportBound a b g n f + batchCount a b g n f

/-- Combined input, consumer and canonical output allowance. This is the
numerical bound appearing at the preloaded exact-count trace boundary,
including its prefix-space allowance, rather than just output size. -/
theorem scheduled_preloaded_le (a b g n : Nat) (f : GIR.CNF.Formula) :
    ScheduledStreamInput.inputBound a b g n f +
      ScheduledStreamInput.timeBound a b g n f +
      234*scheduledBucketExponent a b g n f+365 ≤
        3000*(common a b g n f+1)^5 := by
  let C := upperExponent (scheduledCap a b g n)+1
  let W := (preparedView (scheduledPrepared a b g n f)).width
  let H := coordinateWidth a b g n f
  let L := scheduledBucketExponent a b g n f+1
  let S := supportBound a b g n f
  let J := batchCount a b g n f
  let M := common a b g n f
  have hM : M = C+W+H+L+S+J := rfl
  have hc : C ≤ M := by omega
  have hw : W ≤ M := by omega
  have hh : H ≤ M := by omega
  have hl : L ≤ M := by omega
  have hs : S ≤ M := by omega
  have hj : J ≤ M := by omega
  have hv := volume_le W H L S J M hw hh hl hs hj
  have ht := allowance_le C W H L S J M hc hw hh hl hs hj
  have hb : scheduledBucketExponent a b g n f + 1 = L := rfl
  have h1 : M+1 ≤ (M+1)^5 := by
    calc
      M+1 = (M+1)^1 := by simp
      _ ≤ (M+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : C+2+234*scheduledBucketExponent a b g n f+365 ≤
      1000*(M+1)^5 := by omega
  change C+2+streamBits W H L S J + streamAllowance C W H L S J +
    234*scheduledBucketExponent a b g n f+365 ≤ 3000*(M+1)^5
  omega

/-- Fixed polynomial simulation overhead preserves a sublinear exponent.
The resource premise is explicit and must be discharged on all inputs. -/
theorem fixed_power_sublinear (k : Nat) (E : Nat → Nat)
    (hE : SublinearExponent E) :
    SublinearExponent (fun n => k*E n) := by
  intro q
  obtain ⟨N,hN⟩ := hE (q*k)
  refine ⟨N, fun n hn => ?_⟩
  simpa [Nat.mul_assoc] using hN n hn

theorem polynomial_overhead_le (A M E p K : Nat)
    (h : M+1 ≤ A*2^E) :
    K*(M+1)^p ≤ K*A^p*2^(E*p) := by
  calc
    _ ≤ K*(A*2^E)^p := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h p)
    _ = _ := by rw [mul_pow, pow_mul, Nat.mul_assoc]

/-- Uniform rate for the actual physical support allowance. The density
hypothesis concerns the reduced size N; the schedule depends only on n. -/
theorem uniform_support_rate (C : Nat) :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        supportBound 1 (scheduleRate n) (scheduleRate n) N f ≤ 2^(E n) := by
  let D := 10240*(upperExponent (30720*C+1)+40)
  refine ⟨fun n => D*(scheduleScale n)^15*((n+2).log2+1),
    logarithmic_support_sublinear D 15, ?_⟩
  intro n N hN f hv
  let s := scheduleScale n
  let r := scheduleRate n
  let P := (n+2).log2+1
  let B := 2^(P+1)
  let W := (preparedView (scheduledPrepared 1 r r N f)).width
  let cap := scheduledCap 1 r r N
  have hr := schedule_parameters_valid n
  have hscheme := scheduled_scheme 1 r r N f hr.1 hr.2.1 hr.2.2 hv
  have hw : W = 2*scheduleWidth n := by
    change 2*(scheduledPrepared 1 r r N f).placement.k = 2*universalK (4*r)
    rw [hscheme.dimensions.2]
  have hw' : W ≤ 10240*s^15 := by
    rw [hw]
    have h := scheduleWidth_le n
    change scheduleWidth n ≤ 5120*s^15 at h
    omega
  have hcap : cap ≤ 3*N := by
    unfold cap scheduledCap
    split
    · omega
    · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hbase : n+2 ≤ 2^P := le_two_pow_upperExponent (n+2)
  have hB : n+3 ≤ B := by
    dsimp [B]
    rw [Nat.pow_succ]
    omega
  have hs : s ≤ B := by
    have hlog := Nat.log2_le_self (n+2)
    have hlog' := Nat.log2_le_self ((n+2).log2)
    unfold s scheduleScale
    exact max_le (by omega) (by omega)
  have hn : n ≤ B := by omega
  have hNB : N ≤ C*B^5 := by
    calc
      N ≤ C*s^4*n := hN
      _ ≤ C*B^4*B := Nat.mul_le_mul
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hs 4)) hn
      _ = _ := by ring
  have hWB : W ≤ 10240*B^15 :=
    hw'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 15))
  have hCB : cap ≤ 3*(C*B^5) :=
    hcap.trans (Nat.mul_le_mul_left _ hNB)
  have hBpos : 1 ≤ B^20 := by
    have h : 0 < B^20 := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  have hprod : W*cap+1 ≤ (30720*C+1)*B^20 := by
    calc
      _ ≤ (10240*B^15)*(3*(C*B^5))+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hWB hCB) 1
      _ = 30720*C*B^20+1 := by ring
      _ ≤ 30720*C*B^20+B^20 := Nat.add_le_add_left hBpos _
      _ = _ := by ring
  let U := upperExponent (30720*C+1)
  have hpow : W*cap+1 ≤ 2^(U+20*(P+1)) := by
    calc
      _ ≤ (30720*C+1)*B^20 := hprod
      _ ≤ 2^U*B^20 := Nat.mul_le_mul_right _ (le_two_pow_upperExponent _)
      _ = 2^(U+(P+1)*20) := by
         change 2^U*(2^(P+1))^20 = _
         rw [show (2 : Nat)^(U+(P+1)*20) = 2^U*(2^(P+1))^20 by rw [Nat.pow_add, Nat.pow_mul]]
      _ = _ := by rw [Nat.mul_comm (P+1) 20]
  have hExp : W*(U+20*(P+1)) ≤ D*s^15*P := by
    calc
      _ ≤ (10240*s^15)*((U+40)*P) := Nat.mul_le_mul hw' (by
        have h := Nat.mul_le_mul_left U hP
        simp only [Nat.mul_one] at h
        rw [Nat.add_mul]
        omega)
      _ = _ := by unfold D U; ring
  change (W*cap+1)^W ≤ 2^(D*(scheduleScale n)^15*((n+2).log2+1))
  have hscale : scheduleScale n = s := rfl
  rw [hscale]
  calc
    _ ≤ (2^(U+20*(P+1)))^W := Nat.pow_le_pow_left hpow W
    _ = 2^(W*(U+20*(P+1))) := by rw [← Nat.pow_mul, Nat.mul_comm (U+20*(P+1)) W]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

/-- The two potentially exponential stream dimensions share one uniform
rate on the actual reduced terminal. The batch polynomial prefactor is
retained rather than silently treated as a constant. -/
theorem uniform_terminal_support_and_batches :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n (F : RawCNF n),
      (∀ D ∈ F, D.Nodup) →
      (F.map ExecCNF.clauseSet).Nodup →
      (∀ D ∈ F, D.length ≤ 3) →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      validInput n (toGIR F) = true →
      let t := reduce n (toGIR F)
      let r := scheduleRate n
      supportBound 1 r r t.n t.formula + batchCount 1 r r t.n t.formula ≤
        (1+(3*t.n/r+1)*(2*scheduleWidth n))*2^(E n) := by
  obtain ⟨C,hC⟩ := uniform_terminal_density
  obtain ⟨E,hE,hs⟩ := uniform_support_rate C
  obtain ⟨H,hH,hj⟩ := uniform_terminal_batch_rate
  refine ⟨fun n => E n+H n, sublinearExponent_add hE hH, ?_⟩
  intro n F hnodup hF hw ht hv
  let t := reduce n (toGIR F)
  let r := scheduleRate n
  have hS := hs n t.n (hC n F hnodup hF hw ht) t.formula
    (reduce_validGraph n (toGIR F) hv)
  have hJ := hj n F hnodup hF hw ht hv
  dsimp only at hJ
  let P := (3*t.n/r+1)*(2*scheduleWidth n)
  have h1 : 2^(E n) ≤ 2^(E n+H n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^(H n) ≤ 2^(E n+H n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  change supportBound 1 r r t.n t.formula + batchCount 1 r r t.n t.formula ≤
    (1+P)*2^(E n+H n)
  calc
    _ ≤ 2^(E n)+P*2^(H n) := Nat.add_le_add hS hJ
    _ ≤ 2^(E n+H n)+P*2^(E n+H n) :=
      Nat.add_le_add h1 (Nat.mul_le_mul_left P h2)
    _ = _ := by ring

/-- Even the completely unrestricted mask count suffices for bounding
its *binary length*, as opposed to bounding enumeration time. -/
theorem all_mask_count_le (N cap : Nat) : maskLeafCount N cap ≤ 2^N := by
  induction N generalizing cap with
  | zero => simp [maskLeafCount]
  | succ N ih =>
    rw [maskLeafCount, Nat.pow_succ]
    split
    · have h := ih cap
      omega
    · have h := ih cap
      have h' := ih (cap-1)
      omega

theorem upperExponent_le_succ (x : Nat) : upperExponent x ≤ x+1 :=
  Nat.add_le_add_right (Nat.log2_le_self x) 1

/-- The four numerical dimensions of the actual consumer have a fixed
polynomial allowance even with extremely loose binary-width estimates.
In particular the bound never charges coefficient magnitude as bit width. -/
theorem numeric_dimensions_le (N r : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let k := universalK (4*r)
    let X := N+f.length+k+r+1
    let w := (preparedView (scheduledPrepared 1 r r N f)).width
    (upperExponent (scheduledCap 1 r r N)+1) + w +
      coordinateWidth 1 r r N f + (scheduledBucketExponent 1 r r N f+1) ≤
        1000*(X+1)^5 := by
  dsimp only
  let k := universalK (4*r)
  let X := N+f.length+k+r+1
  let s := preparedView (scheduledPrepared 1 r r N f)
  let cap := scheduledCap 1 r r N
  have hsch := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hvalid := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  have hw : s.width = 2*k := by
    change 2*(scheduledPrepared 1 r r N f).placement.k = 2*k
    rw [hsch.dimensions.2]
  have hg : s.colors = r := hsch.dimensions.1
  have hvar : s.variables.length = N := hvalid.dimensions.1
  have hpred : s.predicates.length = f.length := hvalid.dimensions.2
  have he : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hcap : cap ≤ 3*N := by
    unfold cap scheduledCap
    split
    · omega
    · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r
  have hd : domainCard s.domains ≤ 2^(N/r) := by
    simpa only [Nat.one_mul] using
      scheduled_domainCard_le 1 r r N f (by decide) (by omega) (by omega) hv
  have hdlog := upperExponent_le_of_le_pow _ _ hd
  have hdiv := Nat.div_le_self N r
  have hd' : upperExponent ((s.domains.map List.length).prod) ≤ N+1 := by
    change upperExponent (domainCard s.domains) ≤ N+1
    omega
  have hm := upperExponent_le_of_le_pow _ _
    (all_mask_count_le s.incidences.length cap)
  have hm' : upperExponent (maskLeafCount s.incidences.length cap) ≤ 3*N+1 := by omega
  have hwlog : upperExponent s.width ≤ 2*k+1 := by
    rw [hw]
    exact upperExponent_le_succ _
  have hc : scheduledContractionExponent 1 r r N f ≤
      r*(N+(1+(3*k+2)*(3*N))*(f.length+3*N)) := by
    change s.colors*(s.variables.length+(1+(3*k+2)*s.incidences.length)*
      (s.predicates.length+s.incidences.length)) ≤ _
    rw [hg,hvar,hpred]
    gcongr
  have hb : scheduledBucketExponent 1 r r N f ≤
      2*(N+1)+(3*N+1)+(2*k+1)+r*(N+(1+(3*k+2)*(3*N))*(f.length+3*N)) := by
    change 2*upperExponent ((s.domains.map List.length).prod)+
      upperExponent (maskLeafCount s.incidences.length cap)+upperExponent s.width+
        scheduledContractionExponent 1 r r N f ≤ _
    gcongr
  have hcl : upperExponent cap+1 ≤ 3*N+2 := by
    have h := upperExponent_le_succ cap
    omega
  have hcoord : coordinateWidth 1 r r N f ≤ 2*k*(3*N)+2 := by
    change upperExponent (s.width*cap)+1 ≤ _
    have h := upperExponent_le_succ (s.width*cap)
    have hp : s.width*cap ≤ 2*k*(3*N) := by rw [hw]; gcongr
    omega
  have hN : N ≤ X := by dsimp [X]; omega
  have hf : f.length ≤ X := by dsimp [X]; omega
  have hk : k ≤ X := by dsimp [X]; omega
  have hR : r ≤ X := by dsimp [X]; omega
  change (upperExponent cap+1)+s.width+coordinateWidth 1 r r N f+
    (scheduledBucketExponent 1 r r N f+1) ≤ 1000*(X+1)^5
  calc
    _ ≤ (3*N+2)+2*k+(2*k*(3*N)+2)+
        (2*(N+1)+(3*N+1)+(2*k+1)+r*(N+(1+(3*k+2)*(3*N))*(f.length+3*N))+1) := by
      rw [hw]
      gcongr
    _ ≤ (3*X+2)+2*X+(2*X*(3*X)+2)+
        (2*(X+1)+(3*X+1)+(2*X+1)+X*(X+(1+(3*X+2)*(3*X))*(X+3*X))+1) := by
      gcongr
    _ ≤ _ := by
      have h : 1000*(X+1)^5 =
        ((3*X+2)+2*X+(2*X*(3*X)+2)+
        (2*(X+1)+(3*X+1)+(2*X+1)+X*(X+(1+(3*X+2)*(3*X))*(X+3*X))+1)) +
        (1000*X^5+4964*X^4+9976*X^3+9989*X^2+4988*X+991) := by ring
      omega

set_option maxHeartbeats 2000000 in
/-- Uniform numerical bound for the complete preloaded consumer allowance.
The polynomial prefactor retains reduced size and clause count. It is
polynomial in ambient size and source length on the actual terminal density
envelope, since scheduleWidth and scheduleRate are polynomially bounded.
This does not establish the cost of producing the preloaded configuration. -/
theorem uniform_preloaded_rate (C : Nat) :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        let r := scheduleRate n
        let X := N+f.length+scheduleWidth n+r+1
        ScheduledStreamInput.inputBound 1 r r N f +
          ScheduledStreamInput.timeBound 1 r r N f +
          234*scheduledBucketExponent 1 r r N f+365 ≤
            3000*2000^5*(X+1)^25*2^(E n) := by
  obtain ⟨S,hS,hs⟩ := uniform_support_rate C
  obtain ⟨J,hJ,hj⟩ := uniform_batch_rate C
  refine ⟨fun n => 5*(S n+J n),
    fixed_power_sublinear 5 _ (sublinearExponent_add hS hJ), ?_⟩
  intro n N hN f hv
  let r := scheduleRate n
  let k := scheduleWidth n
  let X := N+f.length+k+r+1
  let P := (3*N/r+1)*(2*k)
  let e := S n+J n
  let A := 2000*(X+1)^5
  have hnum := numeric_dimensions_le N r f (scheduleRate_ge n) hv
  change (upperExponent (scheduledCap 1 r r N)+1) +
    (preparedView (scheduledPrepared 1 r r N f)).width +
    coordinateWidth 1 r r N f+(scheduledBucketExponent 1 r r N f+1) ≤
      1000*(X+1)^5 at hnum
  have hsup := hs n N hN f hv
  have hbatch := hj n N hN f hv
  change supportBound 1 r r N f ≤ 2^(S n) at hsup
  change batchCount 1 r r N f ≤ P*2^(J n) at hbatch
  have hN' : N ≤ X := by dsimp [X]; omega
  have hk : k ≤ X := by dsimp [X]; omega
  have hdiv : 3*N/r ≤ 3*X :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hN')
  have hP : P ≤ (3*X+1)*(2*X) := by
    unfold P
    gcongr
  have h1 : 2^(S n) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have h2 : 2^(J n) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have hp : 1 ≤ 2^e := by have h := Nat.two_pow_pos e; omega
  have hsum : 1000*(X+1)^5+P+2 ≤ A := by
    have h : A = (1000*(X+1)^5+(3*X+1)*(2*X)+2) +
        (1000*X^5+5000*X^4+10000*X^3+9994*X^2+4998*X+998) := by
      unfold A
      ring
    omega
  have hM : common 1 r r N f+1 ≤ A*2^e := by
    have h₀ : common 1 r r N f+1 ≤
        1000*(X+1)^5+2^(S n)+P*2^(J n)+1 := by
      unfold common
      change _ ≤ _
      omega
    calc
      _ ≤ 1000*(X+1)^5+2^(S n)+P*2^(J n)+1 := h₀
      _ ≤ 1000*(X+1)^5*2^e+2^e+P*2^e+2^e := by
        have hbase : 1000*(X+1)^5 ≤ 1000*(X+1)^5*2^e := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1000*(X+1)^5) hp
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add
            hbase h1)
            (Nat.mul_le_mul_left P h2)) hp
      _ = (1000*(X+1)^5+P+2)*2^e := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsum
  change ScheduledStreamInput.inputBound 1 r r N f +
    ScheduledStreamInput.timeBound 1 r r N f +
    234*scheduledBucketExponent 1 r r N f+365 ≤
      3000*2000^5*(X+1)^25*2^(5*e)
  calc
    _ ≤ 3000*(common 1 r r N f+1)^5 := scheduled_preloaded_le _ _ _ _ _
    _ ≤ 3000*A^5*2^(e*5) := polynomial_overhead_le A _ e 5 3000 hM
    _ = _ := by
      have hA : A^5 = 2000^5*(X+1)^25 := by
        unfold A
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hA, Nat.mul_comm e 5, ← Nat.mul_assoc 3000 (2000^5) ((X+1)^25)]

#print axioms uniform_preloaded_rate
#print axioms all_mask_count_le
#print axioms numeric_dimensions_le
#print axioms uniform_terminal_support_and_batches
#print axioms uniform_support_rate
#print axioms volume_le
#print axioms allowance_le
#print axioms scheduled_preloaded_le
#print axioms fixed_power_sublinear
#print axioms polynomial_overhead_le
end GIR.Complexity.CoarseStreamEnvelope
