import GIR.Counting.SchemeCounter
import GIR.Complexity.Enumeration.BatchTraversal
import GIR.Complexity.Representation.BatchRecordModel

/-! Bind the preloaded contraction stream to the actual geographic enumeration.
This is an executable source-level generator, not its finite-machine cost proof.
The reverse accumulator avoids repeated append of the growing batch list. -/
namespace GIR.Complexity.SchemeBatches
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ContractionBatch (Batch)

/-- The exact polynomial whose owner-filtered sum is `schemeContract`. -/
def contractPoly (s : Scheme I H) (eta gamma : H) (axis : Nat) (selection : Mask) : Poly :=
  let selected := s.incidences.zip selection
  product s.width ((List.range s.colors).map fun color => schemeClusterSum s eta gamma axis color selected)

def makeBatch (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) : Batch :=
  ⟨axis,(contractPoly s eta gamma axis mask).map (termWords binaryNat)⟩

theorem makeBatch_terms (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) :
    ((makeBatch s eta gamma axis mask).terms.map TermWords.term) = contractPoly s eta gamma axis mask := by
  unfold makeBatch
  simp only [List.map_map, Function.comp_def, termWords_term binaryNat BatchRecordModel.binaryNat_toNat]
  exact List.map_id _

theorem makeBatch_value (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (mask : Mask) :
    (makeBatch s eta gamma axis mask).value cap = schemeContract s eta gamma axis cap mask := by
  unfold ContractionBatch.Batch.value
  rw [makeBatch_terms]
  rfl

/-- Specialize the common collector to the existing physical consumer. -/
def batchesRev (s : Scheme I H) (cap : Nat) : List Batch :=
  BatchMassEnvelope.collectRev s cap (makeBatch s)

def batches (s : Scheme I H) (cap : Nat) : List Batch := (batchesRev s cap).reverse

private def sumValues (cap : Nat) (bs : List Batch) : Int := (bs.map (Batch.value cap)).sum

theorem batchesRev_value (s : Scheme I H) (cap : Nat) :
    sumValues cap (batchesRev s cap) = countWithScheme s cap :=
  BatchMassEnvelope.collectedRev_values s cap (makeBatch s) (Batch.value cap)
    (fun eta gamma axis mask => makeBatch_value s eta gamma axis cap mask)


theorem batches_value (s : Scheme I H) (cap : Nat) :
    ((batches s cap).map (Batch.value cap)).sum = countWithScheme s cap := by
  unfold batches
  rw [List.map_reverse,List.sum_reverse]
  exact batchesRev_value s cap

#print axioms makeBatch_terms
#print axioms makeBatch_value
#print axioms batchesRev_value
#print axioms batches_value
end GIR.Complexity.SchemeBatches
