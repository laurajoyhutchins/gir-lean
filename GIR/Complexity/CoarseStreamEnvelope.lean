import GIR.Complexity.ScheduledStreamInput
import GIR.Complexity.UniformGrowth
import Mathlib.Tactic

/-! Coarse polynomial overhead at the actual scheduled stream boundary.

This deliberately spends a common resource allowance on every dimension.
It does not assert that the producer is implemented or that its intermediate
storage is bounded by the final stream. -/
namespace GIR.Complexity.CoarseStreamEnvelope
open GIR.Counting GIR.Embedding GIR.RobustRetrieval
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

#print axioms volume_le
#print axioms allowance_le
#print axioms scheduled_preloaded_le
#print axioms fixed_power_sublinear
#print axioms polynomial_overhead_le
end GIR.Complexity.CoarseStreamEnvelope
