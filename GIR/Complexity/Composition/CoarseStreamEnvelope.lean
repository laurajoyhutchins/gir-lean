import GIR.Complexity.Asymptotics.ScheduledDimensionBounds
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Uniform mathematical dimension allowance, not a serialized consumer
time or space bound. Actual execution is bounded by the PolyT certificates. -/
namespace GIR.Complexity.CoarseStreamEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval GIR.SAT.Occurrence GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ScheduledBatchVolume

/-- A common majorant of the typed batch dimensions. -/
def dimensionAllowance (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  common a b g n f + 1

set_option maxHeartbeats 2000000 in
theorem uniform_dimension_rate (C : Nat) :
    ∃ E : Nat → Nat, SublinearExponent E ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        let r := scheduleRate n
        let X := N+f.length+scheduleWidth n+r+1
        dimensionAllowance 1 r r N f ≤ 2000*(X+1)^5*2^(E n) := by
  obtain ⟨S,hS,hs⟩ := uniform_support_rate C
  obtain ⟨J,hJ,hj⟩ := uniform_batch_rate C
  refine ⟨fun n => S n+J n, sublinearExponent_add hS hJ, ?_⟩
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
  exact hM

#print axioms uniform_dimension_rate
end GIR.Complexity.CoarseStreamEnvelope
