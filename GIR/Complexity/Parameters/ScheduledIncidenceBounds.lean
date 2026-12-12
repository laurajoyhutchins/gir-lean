import GIR.Complexity.Geography.PreparedIncidenceSizes
import GIR.Geography.Certification

/-! Physical incidence-size bounds for both branches of the actual schedule.
No polynomial receipt or cost model is needed for these geometric facts. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

private theorem databaseSizeRun_positive (k : Nat) : 0 < databaseSizeRun k := by
  rw [databaseSizeRun_eq, addresses_length]
  exact binom_pos _ _ (by omega)

theorem directIncidence_sizes (g k n : Nat) (f : GIR.CNF.Formula) (i : Incidence)
    (hi : i ∈ (directPrepared g k n f).incidences) :
    i.mask.length ≤ 2*k ∧ i.terms.length ≤ databaseSizeRun k := by
  obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
  have h := databaseSizeRun_positive k
  simp
  omega

theorem scheduledIncidence_sizes (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (i : Incidence) (hi : i ∈ (scheduledPrepared a b g n f).incidences) :
    let k := universalK (4*b)
    i.mask.length ≤ 2*k ∧ i.terms.length ≤ databaseSizeRun k := by
  dsimp only
  unfold scheduledPrepared at hi
  dsimp only at hi
  split at hi
  · exact directIncidence_sizes _ _ _ _ i hi
  · obtain ⟨hm,ht⟩ := placedIncidence_sizes _ _ _ _ f hg hv i hi
    exact ⟨by omega,ht⟩

/-- Every stored term key in the scheduled scheme is a full-width Boolean
marker, independently of the advice, mask, or assignment being enumerated. -/
theorem scheduledIncidence_booleanKeys (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (i : Incidence) (hi : i ∈ (scheduledPrepared a b g n f).incidences)
    (t : LinearTerm) (ht : t ∈ i.terms) :
    t.degree.length = 2*(scheduledPrepared a b g n f).placement.k ∧
      ∀ c ∈ t.degree, c ≤ 1 := by
  have hm := (scheduledPrepared_schemeValid a b g n f ha hab hg hv).markers i hi t ht
  refine ⟨hm.1,?_⟩
  intro c hc
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
  have hj' : j < (preparedView (scheduledPrepared a b g n f)).width := by
    rw [← hm.1]
    exact hj
  have h := hm.2 j hj'
  rw [getElem!_pos t.degree j hj,he] at h
  split at h <;> omega

private theorem zip_incidence_mem (xs : List Incidence) (ys : Mask)
    (z : Incidence × Bool) (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons i xs ih =>
    cases ys with
    | nil => simp at hz
    | cons b ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at hz
      rcases hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (ih ys hz)

/-- Uniform size and key envelope for exactly the zipped incidence list
visited by contraction. Truncated masks are allowed as well. -/
theorem scheduledSelectedIncidence_bounds (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (selection : Mask) (z : Incidence × Bool)
    (hz : z ∈ (scheduledPrepared a b g n f).incidences.zip selection) :
    let p := scheduledPrepared a b g n f
    let k := universalK (4*b)
    (∀ t ∈ z.1.terms, t.degree.length = 2*p.placement.k ∧
      ∀ c ∈ t.degree, c ≤ 1) ∧
    z.1.mask.length ≤ 2*k ∧ z.1.terms.length ≤ databaseSizeRun k := by
  dsimp only
  have hi := zip_incidence_mem _ _ z hz
  exact ⟨fun t ht => scheduledIncidence_booleanKeys a b g n f ha hab hg hv z.1 hi t ht,
    scheduledIncidence_sizes a b g n f (by omega) hv z.1 hi⟩

#print axioms directIncidence_sizes
#print axioms scheduledIncidence_sizes
#print axioms scheduledIncidence_booleanKeys
#print axioms scheduledSelectedIncidence_bounds
end GIR.Complexity
