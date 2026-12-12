import GIR.Complexity.Polynomial.ScheduledClusterProduction
import GIR.Complexity.Polynomial.ClusterFactorBudgets

/-! Compose the native support proof with the prepared factor-construction
receipt. This is a structural source-charge theorem, not a bit-time bound. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

def scheduledClusterVisitEnvelope (a b g n : Nat) (f : GIR.CNF.Formula)
    (selection : Mask) (B : Nat) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap a b g n
  let K := (F*D+1)^s.width
  (2*B+1)*2^(B+1) +
    (((((K+2)*K+1)*K+1)*F)+((K+2)*K)+2+
      scheduledClusterExtraBudget a b g n f selection)*2^B

/-- No abstract factor support, size, or construction charge premise.
The actual cluster variable count is used, including the direct branch. -/
theorem scheduledClusterProduction_envelope (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis color : Nat) (selection : Mask) :
    let p := scheduledPrepared a b g n f
    let B := clusterVariableCount (preparedView p) axis color
    (preparedClusterPolynomialReceipt p eta gamma axis color
      (p.incidences.zip selection)).2 ≤
      scheduledClusterVisitEnvelope a b g n f selection B := by
  dsimp only
  let p := scheduledPrepared a b g n f
  let s := preparedView p
  let F := s.predicates.length+s.incidences.length
  let D := s.width*scheduledCap a b g n
  let K := (F*D+1)^s.width
  let B := clusterVariableCount s axis color
  let C := (((K+2)*K+1)*K+1)*F+((K+2)*K)+2
  let X := scheduledClusterExtraBudget a b g n f selection
  have h := scheduledClusterProduction_cost a b g n f ha hab hg hv
    eta gamma axis color selection
  have hb := clusterPolynomialReceipt_cost_of_valid s
    (scheduledPrepared_schemeValid a b g n f ha hab hg hv) eta gamma axis color selection
  change (preparedClusterPolynomialReceipt p eta gamma axis color (p.incidences.zip selection)).2 ≤
    (clusterPolynomialReceipt s eta gamma axis color (p.incidences.zip selection)).2+X*2^B at h
  change (clusterPolynomialReceipt s eta gamma axis color (p.incidences.zip selection)).2 ≤
    (2*B+1)*2^(B+1)+C*2^B at hb
  change _ ≤ (2*B+1)*2^(B+1)+(C+X)*2^B
  rw [Nat.add_mul C X, ← Nat.add_assoc]
  exact h.trans (Nat.add_le_add_right hb _)

theorem scheduledClusterVisitEnvelope_mono (a b g n : Nat) (f : GIR.CNF.Formula)
    (selection : Mask) {B B' : Nat} (h : B ≤ B') :
    scheduledClusterVisitEnvelope a b g n f selection B ≤
      scheduledClusterVisitEnvelope a b g n f selection B' := by
  unfold scheduledClusterVisitEnvelope
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.add_le_add_right h 1)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h))

theorem scheduledClusterProduction_balancedEnvelope (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis color : Nat) (selection : Mask)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width)
    (hcolor : color < (preparedView (scheduledPrepared a b g n f)).colors) :
    let p := scheduledPrepared a b g n f
    (preparedClusterPolynomialReceipt p eta gamma axis color
      (p.incidences.zip selection)).2 ≤
      scheduledClusterVisitEnvelope a b g n f selection
        (n/g+schemeSlack g (universalK (4*b))) := by
  exact (scheduledClusterProduction_envelope a b g n f ha hab hg hv
    eta gamma axis color selection).trans
    (scheduledClusterVisitEnvelope_mono a b g n f selection
      (scheduled_clusterVariables_le a b g n f ha hab hg hv axis color haxis hcolor))

#print axioms scheduledClusterProduction_envelope
#print axioms scheduledClusterVisitEnvelope_mono
#print axioms scheduledClusterProduction_balancedEnvelope
end GIR.Complexity
