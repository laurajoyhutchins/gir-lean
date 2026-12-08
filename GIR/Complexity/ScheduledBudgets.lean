import GIR.Complexity.OuterMagnitude
import GIR.Geography.SchemeCorrespondence
import GIR.Geography.UnifiedScheme
import Mathlib.Tactic

/-! Discharge abstract visit-budget premises for the actual scheduled
prepared scheme. Both executable branches are included. No construction
time or constant-cost arithmetic assumption is made. -/
namespace GIR.Complexity
open GIR.Counting GIR.Embedding GIR.RobustRetrieval

private theorem range_map_get (xs : List α) [Inhabited α] :
    (List.range xs.length).map (fun j => xs[j]!) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,getElem!_pos xs i hj]

theorem clusterVariableCount_eq_countP (s : Scheme I H) (axis color : Nat) :
    clusterVariableCount s axis color =
      s.variables.countP (fun x => x[axis]! == color) := by
  unfold clusterVariableCount
  rw [← List.countP_eq_length_filter]
  calc
    _ = ((List.range s.variables.length).map (fun j => s.variables[j]!)).countP
        (fun x => x[axis]! == color) := by rw [List.countP_map]; rfl
    _ = _ := by rw [range_map_get]

theorem scheduled_domainCard_le (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    domainCard (preparedView (scheduledPrepared a b g n f)).domains ≤ 2^(a*n/b) := by
  let k := universalK (4*b)
  let p := scheduledPrepared a b g n f
  have h := scheduled_scheme a b g n f ha hab hg hv
  have hbudget := h.budget (fun _ => false)
  rw [encodePreparedAdvice_length] at hbudget
  change b*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) ≤ a*n at hbudget
  have hcap : ∀ block ∈ p.blocks, block.length ≤ 2^(2*p.placement.k) := by
    have hk : p.placement.k = k := h.dimensions.2
    rw [hk]
    by_cases hd : n < paddingThreshold g k
    · intro block hb
      have he : block = [] := by
        simpa [p,scheduledPrepared,k,hd,directPrepared] using hb
      subst block
      simp
    · simpa [p,scheduledPrepared,k,hd] using
        place_hintDomains_capacity g k n (universalD a (4*b)) f (by omega) hv
  exact hintDomains_budget_bound p a b n hcap hbudget (by omega)

theorem scheduled_clusterVariables_le (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (axis color : Nat)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width)
    (hcolor : color < (preparedView (scheduledPrepared a b g n f)).colors) :
    clusterVariableCount (preparedView (scheduledPrepared a b g n f)) axis color ≤
      n/g+schemeSlack g (universalK (4*b)) := by
  have h := scheduled_scheme a b g n f ha hab hg hv
  rw [clusterVariableCount_eq_countP]
  change axis < 2*(scheduledPrepared a b g n f).placement.k at haxis
  change color < (scheduledPrepared a b g n f).placement.g at hcolor
  rw [h.dimensions.2] at haxis
  rw [h.dimensions.1] at hcolor
  exact h.balanced axis haxis color hcolor

theorem scheduled_incidenceCount_le (a b g n : Nat) (f : Formula)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    (preparedView (scheduledPrepared a b g n f)).incidences.length ≤ 3*n := by
  change (scheduledPrepared a b g n f).incidences.length ≤ 3*n
  rw [(scheduled_edge_coverage a b g n f).1]
  exact edges_bound n _ hv

/-- A closed bound on total cluster assignment visits in the scheduled
counter, using only the actual prepared object and admitted graph. -/
theorem scheduled_clusterVisits_le (a b g n : Nat) (f : Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    schemeVisitCharge s (scheduledCap a b g n) (clusterAssignmentVisits s) ≤
      (2^(a*n/b))^2 * maskLeafCount (3*n) (scheduledCap a b g n) *
        ((2*universalK (4*b))*(g*2^(n/g+schemeSlack g (universalK (4*b))))) := by
  let s := preparedView (scheduledPrepared a b g n f)
  have h := scheduled_scheme a b g n f ha hab hg hv
  have hd := scheduled_domainCard_le a b g n f ha hab hg hv
  have hv' := scheduled_incidenceCount_le a b g n f hv
  have hh := schemeClusterVisits_le s (scheduledCap a b g n) (2^(a*n/b))
    (n/g+schemeSlack g (universalK (4*b))) hd
    (fun axis haxis color hcolor =>
      scheduled_clusterVariables_le a b g n f ha hab hg hv axis color haxis hcolor)
  have hw : s.width = 2*universalK (4*b) := by
    change 2*(scheduledPrepared a b g n f).placement.k = _
    rw [h.dimensions.2]
  have hc : s.colors = g := h.dimensions.1
  rw [hw,hc] at hh
  exact hh.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (maskLeafCount_width_mono _ _ _ hv')))

/-- Concrete decoder bound on the large branch, for every enumerated
advice vector and actual incidence. The slot mask width is not assumed:
it is recovered from the same occupied-copy construction. -/
#print axioms clusterVariableCount_eq_countP
#print axioms scheduled_domainCard_le
#print axioms scheduled_clusterVariables_le
#print axioms scheduled_incidenceCount_le
#print axioms scheduled_clusterVisits_le
end GIR.Complexity
