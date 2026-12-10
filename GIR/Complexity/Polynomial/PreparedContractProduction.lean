import GIR.Complexity.Polynomial.ScheduledClusterEnvelope
import GIR.Complexity.Representation.SchemeBatches
import GIR.Complexity.Asymptotics.BatchVolumeArithmetic

/-! Produce the *unfiltered* contraction polynomial using the measured
cluster folds. The ownership scan belongs to the downstream consumer.
Charges here are structural list/operation visits, not bit-machine time. -/
namespace GIR.Complexity.PreparedBatchProduction
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

def clusterReceipts (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) : List (Poly × Nat) :=
  (List.range (preparedView p).colors).map fun color =>
    preparedClusterPolynomialReceipt p eta gamma axis color (p.incidences.zip mask)

def contractReceipt (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) : Poly × Nat :=
  let s := preparedView p
  let cs := clusterReceipts p eta gamma axis mask
  let prod := physicalProductReceipt s.width (cs.map Prod.fst)
  (prod.1,(cs.map Prod.snd).sum+prod.2+s.colors)

theorem contractReceipt_value (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) :
    (contractReceipt p eta gamma axis mask).1 =
      SchemeBatches.contractPoly (preparedView p) eta gamma axis mask := by
  simp [contractReceipt,clusterReceipts,SchemeBatches.contractPoly,
    physicalProductReceipt_value,List.map_map,Function.comp_def,
    preparedClusterPolynomialReceipt_value]
  rfl

/-- Reuse the certified support and count of actual assignment factors
at every cluster accumulation prefix. No inference from final cancellation. -/
theorem clusterSum_support (s : Scheme I H) (hs : SchemeValid s n cap f)
    (eta gamma : H) (axis color : Nat) (mask : Mask) :
    let F := s.predicates.length+s.incidences.length
    let D := s.width*cap
    KeysWithin (BoundedKey s.width (F*D))
      (schemeClusterSum s eta gamma axis color (s.incidences.zip mask)) ∧
    (keys (schemeClusterSum s eta gamma axis color (s.incidences.zip mask))).Nodup := by
  dsimp only
  let F := s.predicates.length+s.incidences.length
  let D := s.width*cap
  let sel := s.incidences.zip mask
  let Q := fun q : Poly => KeysWithin (BoundedKey s.width (F*D)) q ∧ (keys q).Nodup
  let step := fun acc bits =>
    if s.localChecks eta gamma axis color (clusterAssignment s axis color bits) then
      add acc (product s.width
        (clusterFactors s eta axis color sel (clusterAssignment s axis color bits)))
    else acc
  have hbase : Q [] := by simp [Q,KeysWithin,keys]
  have hstep : ∀ bits ∈ words (clusterVariableCount s axis color), ∀ acc,
      Q acc → Q (step acc bits) := by
    intro bits _ acc ha
    let x := clusterAssignment s axis color bits
    let fs := clusterFactors s eta axis color sel x
    have hf := clusterFactors_length_le s eta axis color mask x
    have hfs := clusterFactors_support_of_valid s hs eta axis color mask x
    have hp : KeysWithin (BoundedKey s.width (F*D)) (product s.width fs) := by
      intro e he
      have hb := product_support s.width D fs (fun q hq => (hfs q hq).1) e he
      exact ⟨hb.1,fun j hj => (hb.2 j hj).trans (Nat.mul_le_mul_right D hf)⟩
    change Q (if s.localChecks eta gamma axis color x then add acc (product s.width fs) else acc)
    split
    · exact ⟨keysWithin_add _ _ _ ha.1 hp,keys_add_nodup _ _ ha.2⟩
    · exact ha
  have h := GIR.foldl_preserves Q step (words (clusterVariableCount s axis color)) [] hbase
    (fun acc bits hb ha => hstep bits hb acc ha)
  rw [← clusterPolynomialReceipt_value]
  simp only [clusterPolynomialReceipt,wordsReceipt_value]
  rw [foldReceipt_value _ _ (clusterStepReceipt_value s eta gamma axis color sel)]
  exact h

/-- Conservative common key universe for the outer multiplication.
Its exponent is the actual width, not the number of colors. -/
def outerSupport (s : Scheme I H) (cap : Nat) : Nat :=
  (s.colors*((s.predicates.length+s.incidences.length)*(s.width*cap))+1)^s.width

def outerProductVisits (s : Scheme I H) (cap : Nat) : Nat :=
  let K := outerSupport s cap
  (((K+2)*K+1)*K+1)*s.colors

theorem outerReceipt_bounds (p : Prepared) (n cap : Nat) (f : GIR.CNF.Formula)
    (hs : SchemeValid (preparedView p) n cap f) (eta gamma : Hints)
    (axis : Nat) (mask : Mask) :
    let s := preparedView p
    let cs := clusterReceipts p eta gamma axis mask
    (physicalProductReceipt s.width (cs.map Prod.fst)).2 ≤ outerProductVisits s cap ∧
    (contractReceipt p eta gamma axis mask).1.length ≤ outerSupport s cap := by
  dsimp only
  let s := preparedView p
  let D := (s.predicates.length+s.incidences.length)*(s.width*cap)
  let cs := clusterReceipts p eta gamma axis mask
  let qs := cs.map Prod.fst
  have hlen : qs.length = s.colors := by simp [qs,cs,clusterReceipts,s]
  have hq : ∀ q ∈ qs, KeysWithin (BoundedKey s.width D) q ∧ (keys q).Nodup := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    rw [preparedClusterPolynomialReceipt_value]
    exact clusterSum_support s hs eta gamma axis c mask
  have hc := physicalProductReceipt_cost s.width D qs hq
  have hp := product_support_length_le s.width D qs (fun q hq' => (hq q hq').1)
  rw [hlen] at hc hp
  refine ⟨hc,?_⟩
  change (physicalProductReceipt s.width qs).1.length ≤ _
  rw [physicalProductReceipt_value]
  exact hp

/-- All colors are produced, then multiplied, with no owner filtering. -/
theorem scheduledContractReceipt_cost (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis : Nat) (mask : Mask)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width) :
    let p := scheduledPrepared a b g n f
    let s := preparedView p
    let C := scheduledClusterVisitEnvelope a b g n f mask
      (n/g+schemeSlack g (universalK (4*b)))
    (contractReceipt p eta gamma axis mask).2 ≤
      s.colors*C+outerProductVisits s (scheduledCap a b g n)+s.colors := by
  dsimp only
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let C := scheduledClusterVisitEnvelope a b g n f mask
    (n/g+schemeSlack g (universalK (4*b)))
  have hcs := BatchVolumeArithmetic.sum_le_count_mul (List.range s.colors)
    (fun color => (preparedClusterPolynomialReceipt p eta gamma axis color
      (p.incidences.zip mask)).2) C (fun color hc =>
        scheduledClusterProduction_balancedEnvelope a b g n f ha hab hg hv
          eta gamma axis color mask haxis (List.mem_range.mp hc))
  rw [List.length_range] at hcs
  have hp := (outerReceipt_bounds p n (scheduledCap a b g n) f
    (scheduled_scheme_valid a b g n f ha hab hg hv) eta gamma axis mask).1
  unfold contractReceipt
  dsimp only
  simp only [clusterReceipts,List.map_map,Function.comp_def] at *
  exact Nat.add_le_add_right (Nat.add_le_add hcs hp) _

#print axioms contractReceipt_value
#print axioms clusterSum_support
#print axioms outerReceipt_bounds
#print axioms scheduledContractReceipt_cost
end GIR.Complexity.PreparedBatchProduction
