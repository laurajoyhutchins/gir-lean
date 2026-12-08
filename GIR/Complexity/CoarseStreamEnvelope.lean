import GIR.Complexity.ScheduledStreamInput
import GIR.Complexity.UniformTerminalDensity
import Mathlib.Tactic

/-! Coarse polynomial overhead at the actual scheduled stream boundary.

This deliberately spends a common resource allowance on every dimension.
It does not assert that the producer is implemented or that its intermediate
storage is bounded by the final stream. -/
namespace GIR.Complexity.CoarseStreamEnvelope
open GIR.Counting GIR.Embedding GIR.RobustRetrieval GIR.Reduction GIR.Sparsification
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
def common (a b g n : Nat) (f : Formula) : Nat :=
  (upperExponent (scheduledCap a b g n)+1) +
    (preparedView (scheduledPrepared a b g n f)).width +
    coordinateWidth a b g n f +
    (scheduledBucketExponent a b g n f+1) +
    supportBound a b g n f + batchCount a b g n f

/-- Combined input, consumer and canonical output allowance. This is the
numerical bound appearing at the preloaded exact-count trace boundary,
including its prefix-space allowance, rather than just output size. -/
theorem scheduled_preloaded_le (a b g n : Nat) (f : Formula) :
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
      ∀ f : Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        supportBound 1 (scheduleRate n) (scheduleRate n) N f ≤ 2^(E n) := by
  let D := 10240*(upperExponent (30720*C+1)+40)
  refine ⟨fun n => D*(growthScale n)^15*((n+2).log2+1),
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
    have h : 0 < B^20 := Nat.pow_pos (Nat.two_pow_pos _) _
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
      _ = 2^(U+(P+1)*20) := by dsimp [B]; rw [Nat.pow_add, Nat.pow_mul]
      _ = _ := by rw [Nat.mul_comm (P+1) 20]
  have hExp : W*(U+20*(P+1)) ≤ D*s^15*P := by
    calc
      _ ≤ (10240*s^15)*((U+40)*P) := Nat.mul_le_mul hw' (by
        have h := Nat.mul_le_mul_left U hP
        simp only [Nat.mul_one] at h
        rw [Nat.add_mul]
        omega)
      _ = _ := by unfold D U; ring
  change (W*cap+1)^W ≤ 2^(D*(growthScale n)^15*((n+2).log2+1))
  have hscale : growthScale n = s := rfl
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

#print axioms uniform_terminal_support_and_batches
#print axioms uniform_support_rate
#print axioms volume_le
#print axioms allowance_le
#print axioms scheduled_preloaded_le
#print axioms fixed_power_sublinear
#print axioms polynomial_overhead_le
end GIR.Complexity.CoarseStreamEnvelope
