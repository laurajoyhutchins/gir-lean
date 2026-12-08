import GIR.Complexity.Machine.GeographicAccumulator
import GIR.Complexity.Representation.BucketPrefixes

/-! Canonical input/output and local space for the actual signed callback.
This does not claim that the surrounding parser already supplies its inputs. -/
namespace GIR.Complexity.AccumulatorExecution
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls GeographicAccumulator

/-- Exact local data representation, including canonical zero and clean scratch. -/
def represents (d : Data) (a : SignedTotals) : Prop :=
  d.stacks 0 = binaryNat a.positive ∧ d.stacks 1 = binaryNat a.negative

theorem represents_totals (d : Data) (a : SignedTotals) (h : represents d a) :
    totals d = a := by
  rcases h with ⟨hp,hq⟩
  cases a
  simp [totals,hp,hq,binaryNat_value]

/-- Canonical representation is stronger than equality of the signed readout. -/
theorem command_canonical (d : Data) (a : SignedTotals) (m : Nat)
    (h : represents d a) (hm : d.stacks 2 = binaryNat m) (hc : d.stacks 3 = []) :
    ∃ t e, Eval command t d e ∧
      t ≤ 33*(max (max (d.stacks 0).length (d.stacks 1).length)
        (d.stacks 2).length+1)+32 ∧
      represents e (a.push (d.regs 7) m) ∧ e.stacks 2 = [] ∧ e.stacks 3 = [] := by
  obtain ⟨hp,hq⟩ := h
  cases hs : d.regs 7 with
  | false =>
    obtain ⟨t,e,he,ht,h0,h1,h2,h3⟩ := callBucket_eval false d hc
    change t ≤ 33*(max (d.stacks 0).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 0 = binaryNat (CounterPrograms.value (d.stacks 0)+CounterPrograms.value (d.stacks 2)) at h0
    change e.stacks 1 = d.stacks 1 at h1
    have hbound : max (d.stacks 0).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_false hs he,by omega,?_,h2,h3⟩
    simp [represents,SignedTotals.push,h0,h1,hp,hq,hm,binaryNat_value]
  | true =>
    obtain ⟨t,e,he,ht,h1,h0,h2,h3⟩ := callBucket_eval true d hc
    change t ≤ 33*(max (d.stacks 1).length (d.stacks 2).length+1)+31 at ht
    change e.stacks 1 = binaryNat (CounterPrograms.value (d.stacks 1)+CounterPrograms.value (d.stacks 2)) at h1
    change e.stacks 0 = d.stacks 0 at h0
    have hbound : max (d.stacks 1).length (d.stacks 2).length ≤
        max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length := by omega
    refine ⟨t+1,e,.ite_true hs he,by omega,?_,h2,h3⟩
    simp [represents,SignedTotals.push,h0,h1,hp,hq,hm,binaryNat_value]

/-- Charge actual instructions and every local stack bit at every source
trace prefix, including the carry and normalization phases. -/
theorem canonical_execution (d : Data) (a : SignedTotals) (m B : Nat)
    (h : represents d a) (hm : d.stacks 2 = binaryNat m) (hc : d.stacks 3 = [])
    (hmass : a.positive+a.negative ≤ 2^B) (hmag : m ≤ 2^B) :
    ∃ t e, Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ 33*B+99 ∧ represents e (a.push (d.regs 7) m) ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] ∧
      ∀ j c, j ≤ t → Trace program j (d.withPC (some program.entry)) c →
        dataBits c ≤ 36*B+102 := by
  obtain ⟨t,e,he,ht,hrep,h2,h3⟩ := command_canonical d a m h hm hc
  obtain ⟨hp,hq⟩ := h
  have hpl : (d.stacks 0).length ≤ B+1 := by rw [hp]; apply binaryNat_length_le; omega
  have hql : (d.stacks 1).length ≤ B+1 := by rw [hq]; apply binaryNat_length_le; omega
  have hml : (d.stacks 2).length ≤ B+1 := by rw [hm]; exact binaryNat_length_le hmag
  have hmax : max (max (d.stacks 0).length (d.stacks 1).length) (d.stacks 2).length ≤ B+1 := by omega
  have hT : t+1 ≤ 33*B+99 := by omega
  have hstart : dataBits (d.withPC (some program.entry)) ≤ 3*(B+1) := by
    simp only [dataBits,stackBits,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
    change (d.stacks 0).length + ((d.stacks 1).length + ((d.stacks 2).length + (d.stacks 3).length)) ≤ _
    rw [hc]
    simp only [List.length_nil,Nat.add_zero]
    omega
  refine ⟨t+1,e,compiled_halt_trace he 0 0,hT,hrep,h2,h3,?_⟩
  intro j c hj htrace
  have hspace := trace_dataBits program htrace
  omega

open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

/-- Instantiate the local machine trace with the actual scheduled term and
recorded prefix. Sign/magnitude decoding and admission by the ownership
scan are explicit premises, not performed for free by this callback. -/
theorem scheduled_owned_execution (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (axis : Nat) (mask : Mask) (key : Exponent) (z : Int)
    (ht : let s := preparedView (scheduledPrepared a b g n f)
      (key,z) ∈ contractPoly s (s.unpack eta) (s.unpack gamma) axis mask)
    (state : SignedTotals) (hstate : state ∈ (BucketPrefixes.scheduledHistory a b g n f).visited)
    (d : Data) (hr : represents d state) (hm : d.stacks 2 = binaryNat z.natAbs)
    (hsign : d.regs 7 = decide (z < 0)) (hc : d.stacks 3 = [])
    (howner : (owner (scheduledCap a b g n) key == some axis) = true) :
    let B := scheduledBucketExponent a b g n f
    ∃ t e, Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ 33*B+99 ∧ represents e (ownedTotals (scheduledCap a b g n) axis [(key,z)] state) ∧
      e.stacks 2 = [] ∧ e.stacks 3 = [] ∧
      ∀ j c, j ≤ t → Trace program j (d.withPC (some program.entry)) c →
        dataBits c ≤ 36*B+102 := by
  let B := scheduledBucketExponent a b g n f
  have hmass := BucketPrefixes.scheduled_prefix_mass a b g n f hg hv state hstate
  have hcoef := storedCoefficient_le_mass _ key z ht
  have hcontract := scheduled_contract_polynomial_mass a b g n f hg hv eta gamma he axis mask
  have hexp := scheduled_contraction_exponent a b g n f
  have hB : scheduledContractionExponent a b g n f ≤ B := by
    unfold B scheduledBucketExponent
    dsimp only
    omega
  have hmag : z.natAbs ≤ 2^B :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans hcoef hcontract) hexp)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hB)
  obtain ⟨t,e,htrace,hT,hrep,h2,h3,hspace⟩ :=
    canonical_execution d state z.natAbs B hr hm hc hmass hmag
  refine ⟨t,e,htrace,hT,?_,h2,h3,hspace⟩
  have ho : owner (scheduledCap a b g n) key = some axis := by simpa using howner
  simpa [ownedTotals,SignedTotals.addInt,ho,hsign] using hrep

#print axioms represents_totals
#print axioms command_canonical
#print axioms canonical_execution
#print axioms scheduled_owned_execution
end GIR.Complexity.AccumulatorExecution
