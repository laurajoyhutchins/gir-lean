import GIR.Complexity.Polynomial.PreparedContractProduction
import GIR.Complexity.Representation.ScheduledBatchMass
import GIR.Complexity.Enumeration.TraversalProjection

/-! Attach the contraction receipt to the actual record collector.
The charge includes one emission visit per physical term, but does NOT
charge binaryNat conversion, framing copies, indexing or bit arithmetic.
The receipt is not a finite-machine program. -/
namespace GIR.Complexity.PreparedBatchProduction
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ContractionBatch (Batch)

def batchReceipt (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) : Batch × Nat :=
  let out := contractReceipt p eta gamma axis mask
  (⟨axis,out.1.map (termWords binaryNat)⟩,out.2+out.1.length+1)

theorem batchReceipt_value (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) :
    (batchReceipt p eta gamma axis mask).1 =
      SchemeBatches.makeBatch (preparedView p) eta gamma axis mask := by
  simp [batchReceipt,SchemeBatches.makeBatch,contractReceipt_value]

private theorem clauseBudget_mono (p : Prepared) (D m t : Nat) {E E' : Nat}
    (h : E ≤ E') : clauseVisitBudget p D m t E ≤ clauseVisitBudget p D m t E' := by
  let u := 2*p.placement.k
  let K := (E*D+1)^u
  let K' := (E'*D+1)^u
  have hk : K ≤ K' := Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right D h) 1) _
  have hA : (K+2)*K ≤ (K'+2)*K' :=
    Nat.mul_le_mul (Nat.add_le_add_right hk 2) hk
  have hP : (((K+2)*K+1)*K+1) ≤ (((K'+2)*K'+1)*K'+1) :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hA 1) hk) 1
  have hp := Nat.mul_le_mul hP h
  have hl := Nat.mul_le_mul_left (literalVisitBudget p D m t) h
  change E+literalVisitBudget p D m t*E+(((K+2)*K+1)*K+1)*E+K+E+(K+2)*K+1 ≤
    E'+literalVisitBudget p D m t*E'+(((K'+2)*K'+1)*K'+1)*E'+K'+E'+(K'+2)*K'+1
  omega

private theorem clusterFactorBudget_mono (p : Prepared) (D m t : Nat) {E E' : Nat}
    (h : E ≤ E') :
    clusterFactorVisitBudget p D m t E ≤ clusterFactorVisitBudget p D m t E' := by
  unfold clusterFactorVisitBudget
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (clauseBudget_mono p D m t h))
    (Nat.mul_le_mul_right _ h)

/-- A full-length dummy mask is used only in the mathematical budget.
Its contents are irrelevant to the bound, and it is never enumerated
or constructed by the executable producer. -/
def fullEnvelopeMask (p : Prepared) : Mask := List.replicate p.incidences.length false

theorem clusterEnvelope_mask_le (a b g n : Nat) (f : GIR.CNF.Formula)
    (mask : Mask) (B : Nat) :
    scheduledClusterVisitEnvelope a b g n f mask B ≤
      scheduledClusterVisitEnvelope a b g n f
        (fullEnvelopeMask (scheduledPrepared a b g n f)) B := by
  let p := scheduledPrepared a b g n f
  have h : (p.incidences.zip mask).length ≤ (p.incidences.zip (fullEnvelopeMask p)).length := by
    simp [fullEnvelopeMask,List.length_zip]
  unfold scheduledClusterVisitEnvelope scheduledClusterExtraBudget
  dsimp only
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  exact clusterFactorBudget_mono _ _ _ _ h

def batchVisitEnvelope (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := n/g+schemeSlack g (universalK (4*b))
  s.colors*scheduledClusterVisitEnvelope a b g n f (fullEnvelopeMask p) B+
    outerProductVisits s cap+s.colors+outerSupport s cap+1

theorem scheduledBatchReceipt_cost (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis : Nat) (mask : Mask)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width) :
    (batchReceipt (scheduledPrepared a b g n f) eta gamma axis mask).2 ≤
      batchVisitEnvelope a b g n f := by
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let cap := scheduledCap a b g n
  let B := n/g+schemeSlack g (universalK (4*b))
  have hc := scheduledContractReceipt_cost a b g n f ha hab hg hv eta gamma axis mask haxis
  have hm := Nat.mul_le_mul_left s.colors (clusterEnvelope_mask_le a b g n f mask B)
  have hlen := (outerReceipt_bounds p n cap f
    (scheduled_scheme_valid a b g n f ha hab hg hv) eta gamma axis mask).2
  change (contractReceipt p eta gamma axis mask).2+(contractReceipt p eta gamma axis mask).1.length+1 ≤
    s.colors*scheduledClusterVisitEnvelope a b g n f (fullEnvelopeMask p) B+
      outerProductVisits s cap+s.colors+outerSupport s cap+1
  change (contractReceipt p eta gamma axis mask).2 ≤
    s.colors*scheduledClusterVisitEnvelope a b g n f mask B+
      outerProductVisits s cap+s.colors at hc
  change (contractReceipt p eta gamma axis mask).1.length ≤ outerSupport s cap at hlen
  change s.colors*scheduledClusterVisitEnvelope a b g n f mask B ≤
    s.colors*scheduledClusterVisitEnvelope a b g n f (fullEnvelopeMask p) B at hm
  omega

/-- The existing collector, now with the actual measured producer as
its emitter. Receipt metadata is retained only for source accounting. -/
def scheduledBatchReceipts (a b g n : Nat) (f : GIR.CNF.Formula) : List (Batch × Nat) :=
  let p := scheduledPrepared a b g n f
  BatchMassEnvelope.collect (preparedView p) (scheduledCap a b g n) (batchReceipt p)

theorem scheduledBatchReceipts_value (a b g n : Nat) (f : GIR.CNF.Formula) :
    (scheduledBatchReceipts a b g n f).map Prod.fst =
      ScheduledBatchMass.scheduledBatches a b g n f := by
  unfold scheduledBatchReceipts ScheduledBatchMass.scheduledBatches
    BatchMassEnvelope.collect SchemeBatches.batches
  rw [List.map_reverse]
  unfold SchemeBatches.batchesRev BatchMassEnvelope.collectRev
  rw [TraversalProjection.reverseCollector_project]
  simp only [batchReceipt_value, BatchMassEnvelope.collectRev]

/-- Complete physical contraction and term-emission visit sum. Uses
the actual enumerated advice domains, masks and axes, not an oracle. -/
theorem scheduledBatchReceipts_charge (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ((scheduledBatchReceipts a b g n f).map Prod.snd).sum ≤
      ((s.domains.map List.length).prod)^2 *
        maskLeafCount s.incidences.length (scheduledCap a b g n) * s.width *
        batchVisitEnvelope a b g n f := by
  unfold scheduledBatchReceipts
  apply BatchMassEnvelope.collect_charge
  intro eta _ gamma _ axis haxis mask
  exact scheduledBatchReceipt_cost a b g n f ha hab hg hv _ _ axis mask haxis

#print axioms batchReceipt_value
#print axioms clusterEnvelope_mask_le
#print axioms scheduledBatchReceipt_cost
#print axioms scheduledBatchReceipts_value
#print axioms scheduledBatchReceipts_charge
end GIR.Complexity.PreparedBatchProduction
