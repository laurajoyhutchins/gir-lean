import GIR.Complexity.Representation.BatchCoefficientMassBounds
import GIR.Complexity.Representation.SchemeBatches

/-! Bind the resource envelope to the actual encoded contraction batches.
The generator and its machine cost remain distinct obligations. -/
namespace GIR.Complexity.ScheduledBatchMass
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open ContractionBatch (Batch)

theorem makeBatch_mass (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) :
    (SchemeBatches.makeBatch s eta gamma axis mask).mass =
      coefficientMass (contractPoly s eta gamma axis mask) := by
  rw [coefficientMass_eq_sum_natAbs]
  unfold Batch.mass PolynomialMachine.remainingMass
  change (((SchemeBatches.makeBatch s eta gamma axis mask).terms.map
    ((fun t : Exponent × Int => t.2.natAbs) ∘ TermWords.term)).sum) = _
  rw [← List.map_map, SchemeBatches.makeBatch_terms]
  rfl

theorem batches_collect (s : Scheme I H) (cap : Nat) :
    SchemeBatches.batches s cap = BatchMassEnvelope.collect s cap (SchemeBatches.makeBatch s) := rfl

def scheduledBatches (a b g n : Nat) (f : GIR.CNF.Formula) : List Batch :=
  SchemeBatches.batches (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n)

theorem scheduled_batches_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ContractionStream.remaining (scheduledBatches a b g n f) ≤ 2^(scheduledBucketExponent a b g n f) := by
  unfold scheduledBatches ContractionStream.remaining
  rw [batches_collect]
  exact BatchMassEnvelope.scheduled_collect_mass a b g n f hg hv _ Batch.mass
    (fun eta gamma axis mask => makeBatch_mass _ eta gamma axis mask)

theorem scheduled_batches_value (a b g n : Nat) (f : GIR.CNF.Formula) :
    ((scheduledBatches a b g n f).map (Batch.value (scheduledCap a b g n))).sum =
      (scheduledTotals a b g n f).value := by
  rw [scheduledTotals_value]
  exact SchemeBatches.batches_value _ _

theorem scheduled_batches_length (a b g n : Nat) (f : GIR.CNF.Formula) :
    let s := preparedView (scheduledPrepared a b g n f)
    (scheduledBatches a b g n f).length ≤
      ((s.domains.map List.length).prod)^2 * maskLeafCount s.incidences.length (scheduledCap a b g n) * s.width := by
  unfold scheduledBatches
  rw [batches_collect]
  exact BatchMassEnvelope.collect_length _ _ _

#print axioms makeBatch_mass
#print axioms batches_collect
#print axioms scheduled_batches_mass
#print axioms scheduled_batches_value
#print axioms scheduled_batches_length
end GIR.Complexity.ScheduledBatchMass
