import GIR.Complexity.Representation.ScheduledBatchMass
import GIR.Complexity.Representation.BatchVolume
import GIR.Complexity.Enumeration.BatchTraversal
import GIR.Complexity.Parameters.ScheduledSupport

/-! Apply the existing admitted-scheme degree and unique-support bounds
to the actual generated batches. This is an input-volume and consumer
allowance theorem, not a measured implementation of the batch generator. -/
namespace GIR.Complexity.ScheduledBatchVolume
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProgramEncoding
open BatchVolume BatchVolumeArithmetic ScheduledBatchMass

/-- The support cardinality comes from key uniqueness and coordinate
degree, never from the absolute mass of coefficients. -/
theorem makeBatch_within (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (hs : SchemeValid s n cap f) (eta gamma : H) (axis : Nat) (mask : Mask)
    (ha : axis < s.width) (hm : mask.length = s.incidences.length) (B : Nat)
    (hMass : coefficientMass (contractPoly s eta gamma axis mask) ≤ 2^B) :
    batchWithin s.width (upperExponent (s.width*cap)+1) (B+1)
      ((s.width*cap+1)^s.width) (SchemeBatches.makeBatch s eta gamma axis mask) := by
  let p := contractPoly s eta gamma axis mask
  have hsupport : KeysWithin (BoundedKey s.width (s.width*cap)) p ∧
      (keys p).Nodup ∧ p.length ≤ (s.width*cap+1)^s.width :=
    scheme_contract_physical_support s n cap f hs eta gamma axis mask ha hm
  obtain ⟨hk,_,hlen⟩ := hsupport
  refine ⟨ha,?_,?_⟩
  · simpa [SchemeBatches.makeBatch,SchemeBatches.contractPoly,p,contractPoly] using hlen
  · intro w hw
    change w ∈ p.map (termWords binaryNat) at hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    rcases t with ⟨e,c⟩
    have he : BoundedKey s.width (s.width*cap) e :=
      hk e (List.mem_map.mpr ⟨(e,c),ht,rfl⟩)
    have hcoef := storedCoefficient_le_mass p e c ht
    refine ⟨binaryNat_length_le (Nat.le_trans hcoef hMass),?_,?_⟩
    · simpa [termWords] using Nat.le_of_eq he.1
    · intro coord hcoord
      change coord ∈ e.map binaryNat at hcoord
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hcoord
      exact binaryNat_length_le
        (Nat.le_trans (he.2 x hx) (le_two_pow_upperExponent (s.width*cap)))

theorem scheduled_batches_within (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ∀ batch ∈ scheduledBatches a b g n f,
      batchWithin s.width (coordinateWidth a b g n f)
        (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) batch := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  have hs := scheduled_scheme_valid a b g n f ha hab hg hv
  have hB : scheduledContractionExponent a b g n f ≤ scheduledBucketExponent a b g n f := by
    unfold scheduledBucketExponent
    dsimp only
    omega
  unfold scheduledBatches SchemeBatches.batches SchemeBatches.batchesRev
  apply BatchTraversal.traversal_all s cap (SchemeBatches.makeBatch s)
  intro eta heta gamma hgamma axis haxis mask hmask
  have hp := scheduled_contract_polynomial_mass a b g n f hg hv eta gamma heta axis mask
  have hpow := scheduled_contraction_exponent a b g n f
  have hmass : coefficientMass (contractPoly s (s.unpack eta) (s.unpack gamma) axis mask) ≤
      2^(scheduledBucketExponent a b g n f) :=
    Nat.le_trans (Nat.le_trans hp hpow) (Nat.pow_le_pow_right (by decide : 0 < 2) hB)
  exact makeBatch_within s n cap f hs _ _ axis mask haxis hmask _ hmass

theorem scheduled_stream_length (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    (encodeRecords ((scheduledBatches a b g n f).map ContractionBatch.Batch.payload)).length ≤
      streamBits s.width (coordinateWidth a b g n f) (scheduledBucketExponent a b g n f+1)
        (supportBound a b g n f) (batchCount a b g n f) := by
  exact stream_length_le _ _ _ _ _ _ (scheduled_batches_length a b g n f)
    (scheduled_batches_within a b g n f ha hab hg hv)

theorem scheduled_stream_allowance (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    let cap := scheduledCap a b g n
    4+ContractionStream.budget (binaryNat cap) (scheduledBucketExponent a b g n f)
      (scheduledBatches a b g n f) ≤
      streamAllowance (upperExponent cap+1) s.width (coordinateWidth a b g n f)
        (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) (batchCount a b g n f) := by
  exact stream_cost_le _ _ _ _ _ _ _ _
    (binaryNat_length_le (le_two_pow_upperExponent _)) (scheduled_batches_length a b g n f)
    (scheduled_batches_within a b g n f ha hab hg hv)

#print axioms makeBatch_within
#print axioms scheduled_batches_within
#print axioms scheduled_stream_length
#print axioms scheduled_stream_allowance
end GIR.Complexity.ScheduledBatchVolume

/-! Numerical allowances for the preloaded serialized consumer. The machine
state and trace proofs remain in ScheduledStreamInput. -/
namespace GIR.Complexity.ScheduledStreamInput
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ScheduledBatchMass ScheduledBatchVolume BatchVolumeArithmetic

def volumeBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  streamBits s.width (coordinateWidth a b g n f) (scheduledBucketExponent a b g n f+1)
    (supportBound a b g n f) (batchCount a b g n f)

def timeBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  streamAllowance (upperExponent (scheduledCap a b g n)+1) s.width (coordinateWidth a b g n f)
    (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) (batchCount a b g n f)

def inputBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  upperExponent (scheduledCap a b g n)+3+volumeBound a b g n f

end GIR.Complexity.ScheduledStreamInput
