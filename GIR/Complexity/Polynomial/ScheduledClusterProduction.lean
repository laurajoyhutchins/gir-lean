import GIR.Complexity.Polynomial.PreparedFactorBounds
import GIR.Complexity.Parameters.ScheduledIncidenceBounds

/-! Instantiate the cluster production receipt with the actual scheduled
geographic object. Only the already existing base cluster product receipt
remains on the right hand side, to be bounded by ClusterFactorBudgets. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

def scheduledClusterExtraBudget (a b g n : Nat) (f : GIR.CNF.Formula)
    (selection : Mask) : Nat :=
  let p := scheduledPrepared a b g n f
  let k := universalK (4*b)
  2*p.keys.length*(p.blocks.map List.length).sum+p.blocks.length+
    clusterFactorVisitBudget p 1 (2*k) (databaseSizeRun k)
      (p.incidences.zip selection).length

/-- All incidence envelope hypotheses are discharged using the actual
prepared object, not an assumed factor-cost oracle. -/
theorem scheduledClusterProduction_cost (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis color : Nat) (selection : Mask) :
    let p := scheduledPrepared a b g n f
    let selected := p.incidences.zip selection
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).2 ≤
      (clusterPolynomialReceipt (preparedView p) eta gamma axis color selected).2 +
      scheduledClusterExtraBudget a b g n f selection *
        2^(clusterVariableCount (preparedView p) axis color) := by
  dsimp only
  let p := scheduledPrepared a b g n f
  let k := universalK (4*b)
  let selected := p.incidences.zip selection
  have h (z : Incidence × Bool) (hz : z ∈ selected) :=
    scheduledSelectedIncidence_bounds a b g n f ha hab hg hv selection z hz
  exact preparedClusterPolynomialReceipt_uniform p eta gamma axis color selected
    1 (2*k) (databaseSizeRun k)
    (fun z hz t ht => (h z hz).1 t ht)
    (fun z hz => (h z hz).2.1)
    (fun z hz => (h z hz).2.2)

/-- Replace the actual number of assignments in the additional charge
with the existing admitted geographic balance bound. -/
theorem scheduledClusterProduction_balancedCost (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis color : Nat) (selection : Mask)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width)
    (hcolor : color < (preparedView (scheduledPrepared a b g n f)).colors) :
    let p := scheduledPrepared a b g n f
    let selected := p.incidences.zip selection
    (preparedClusterPolynomialReceipt p eta gamma axis color selected).2 ≤
      (clusterPolynomialReceipt (preparedView p) eta gamma axis color selected).2 +
      scheduledClusterExtraBudget a b g n f selection *
        2^(n/g+schemeSlack g (universalK (4*b))) := by
  dsimp only
  have h := scheduledClusterProduction_cost a b g n f ha hab hg hv
    eta gamma axis color selection
  have hb := scheduled_clusterVariables_le a b g n f ha hab hg hv
    axis color haxis hcolor
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hb)) _)

#print axioms scheduledClusterProduction_cost
#print axioms scheduledClusterProduction_balancedCost
end GIR.Complexity
