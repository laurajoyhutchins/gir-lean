import GIR.Counting.ContractionDegree
import GIR.Scheme.Contract

/-! Discharge the cluster accounting hypotheses using the actual scheme
contract and the full-width executable selection mask. -/
namespace GIR.Counting
open GIR.RobustRetrieval

private theorem selected_mem_incidence (s : Scheme I H) (m : Mask)
    (hm : m.length = s.incidences.length) (z : I × Bool)
    (hz : z ∈ s.incidences.zip m) : z.1 ∈ s.incidences := by
  rw [← List.map_fst_zip (Nat.le_of_eq hm.symm)]
  exact List.mem_map.mpr ⟨z,hz,rfl⟩

private theorem weight_count (m : Mask) : m.countP id = weight m := by
  induction m with
  | nil => rfl
  | cons b m ih => cases b <;> simp [weight,ih,Nat.add_comm]

private theorem zip_selected_count (xs : List I) (m : Mask)
    (hm : m.length = xs.length) : ((xs.zip m).filter Prod.snd).length = weight m := by
  have h : (xs.zip m).map Prod.snd = m := List.map_snd_zip (Nat.le_of_eq hm)
  calc
    _ = (xs.zip m).countP Prod.snd := List.countP_eq_length_filter.symm
    _ = ((xs.zip m).map Prod.snd).countP id := by rw [List.countP_map]; rfl
    _ = weight m := by rw [h,weight_count]

private theorem address_axis_lt (s : Scheme I H) (h : SchemeValid s n cap f)
    (a : List Nat) (hm : a ∈ s.variables ++ s.predicates) (axis : Nat)
    (ha : axis < s.width) : a[axis]! < s.colors := by
  have hh := h.addresses a hm
  have hl : axis < a.length := by simpa [hh.1] using ha
  rw [getElem!_pos a axis hl]
  exact hh.2 _ (List.getElem_mem hl)

/-- Every stored exponent in the actual cluster contraction satisfies both
    the global admitted total degree budget and the mask-weight lower bound. -/
theorem schemeValid_contract_degreeWindow (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) :
    DegreeWindow s.width axis (s.width * cap) (weight m)
      (product s.width ((List.range s.colors).map fun c =>
        schemeClusterSum s eta gamma axis c (s.incidences.zip m))) := by
  let xs := s.incidences.zip m
  have hi : ∀ z ∈ xs, z.1 ∈ s.incidences := selected_mem_incidence s m hm
  have hw : ∀ z ∈ xs, ∀ t ∈ s.terms z.1, t.degree.length = s.width :=
    fun z hz t ht => (h.markers z.1 (hi z hz) t ht).1
  have hr : ∀ z ∈ xs, (s.edge z.1).1 < s.predicates.length := by
    intro z hz
    rw [h.dimensions.2]
    exact (h.endpoints z.1 (hi z hz)).1
  have hc : ∀ row < s.predicates.length, s.predicates[row]![axis]! < s.colors := by
    intro row hrow
    apply address_axis_lt s h _ _ axis ha
    apply List.mem_append_right
    rw [getElem!_pos s.predicates row hrow]
    exact List.getElem_mem hrow
  have hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors := by
    intro z hz
    have hb : (s.edge z.1).2 < s.variables.length := by
      rw [h.dimensions.1]
      exact (h.endpoints z.1 (hi z hz)).2
    apply address_axis_lt s h _ _ axis ha
    apply List.mem_append_left
    rw [getElem!_pos s.variables (s.edge z.1).2 hb]
    exact List.getElem_mem hb
  have hd := schemeContractProduct_degreeWindow s eta gamma axis xs hw hr hc hv
  have hbudget : (xs.map fun z => incidenceDegreeBudget s z.1).sum ≤ s.width * cap := by
    have he : xs.map (fun z => incidenceDegreeBudget s z.1) = s.incidences.map (incidenceDegreeBudget s) := by
      rw [← List.map_fst_zip (l₁ := s.incidences) (l₂ := m) (Nat.le_of_eq hm.symm),List.map_map]
      rfl
    rw [he]
    exact h.degreeBudget
  have hcount : (xs.filter Prod.snd).length = weight m := zip_selected_count s.incidences m hm
  rw [hcount] at hd
  exact degreeWindow_mono hd hbudget (Nat.le_refl _)

/-- Omitted full-width selections make exactly zero contribution, for every
    advice pair and valid axis, even without any cancellation hypothesis. -/
theorem schemeContract_highWeight_zero (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) (hc : cap < weight m) :
    schemeContract s eta gamma axis cap m = 0 := by
  have hd := schemeValid_contract_degreeWindow s h eta gamma axis m ha hm
  unfold schemeContract
  dsimp only
  rw [degreeWindow_filter_empty hd ha hc]
  rfl

#print axioms schemeValid_contract_degreeWindow
#print axioms schemeContract_highWeight_zero
end GIR.Counting
