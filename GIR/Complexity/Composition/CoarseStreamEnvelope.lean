import GIR.Complexity.Asymptotics.ScheduledDimensionBounds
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
#print axioms volume_le
#print axioms allowance_le
#print axioms scheduled_preloaded_le
end GIR.Complexity.CoarseStreamEnvelope
