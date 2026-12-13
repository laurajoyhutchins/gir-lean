import GIR.Counting.AdviceEnumeration
import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration
import GIR.Foundations.FiniteSums

/-! Zero-cap ownership boundary. The scalar counter uses these facts directly. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

/-- A nonempty exponent of total degree zero has owner zero. -/
theorem zero_degree_owner (e : Exponent) (he : 0 < e.length)
    (hd : e.sum ≤ 0) : owner 0 e = some 0 := by
  cases e with
  | nil => simp at he
  | cons d ds =>
    have hz : d = 0 := by
      simp only [List.sum_cons] at hd
      omega
    rw [owner_eq_firstEligibleAxisFrom]
    simp [firstEligibleAxisFrom,hz]

/-- Zero cap determines the entire ownership observation, not only later-axis
vanishing. Both scalar replacement and axis pruning use this statement. -/
theorem zeroCap_ownedSum {w a lo : Nat} {p : Poly}
    (hw : 0 < w) (hd : DegreeBounds w a 0 lo p) :
    ownedSum 0 a p = if a = 0 then atOne p else 0 := by
  have hz : ∀ t ∈ p, owner 0 t.1 = some 0 := by
    intro t ht
    have hb := hd t ht
    exact zero_degree_owner t.1 (by simpa [hb.1] using hw) hb.2.1
  unfold ownedSum
  by_cases ha : a = 0
  · subst a
    have hf : p.filter (fun (e,_) => owner 0 e == some 0) = p := by
      apply List.filter_eq_self.mpr
      intro t ht
      simp [hz t ht]
    rw [hf]
    rfl
  · have hf : p.filter (fun (e,_) => owner 0 e == some a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have hne : (0 : Nat) ≠ a := Ne.symm ha
      simp [hz t ht,hne]
    simp [hf,ha]

/-- At zero cap every admitted incidence term has total degree zero.
This needs no redistribution of a positive global degree budget. -/
private theorem zeroCap_term (s : Scheme I H) (h : SchemeValid s n 0 f)
    (i : I) (hi : i ∈ s.incidences) (t : LinearTerm) (ht : t ∈ s.terms i) :
    t.degree.length = s.width ∧ t.degree.sum ≤ 0 := by
  have hb : (s.incidences.map (incidenceMaxTotalDegree s)).sum ≤ 0 := by
    have hd := h.degreeBudget
    change (s.incidences.map (incidenceMaxTotalDegree s)).sum ≤ s.width * 0 at hd
    simpa only [Nat.mul_zero] using hd
  have hm : incidenceMaxTotalDegree s i ∈ s.incidences.map (incidenceMaxTotalDegree s) :=
    List.mem_map.mpr ⟨i,hi,rfl⟩
  have aux (xs : List Nat) (k : Nat) (hk : k ∈ xs) : k ≤ xs.sum := by
    induction xs with
    | nil => simp at hk
    | cons a xs ih =>
      simp only [List.mem_cons] at hk
      simp only [List.sum_cons]
      rcases hk with rfl | hk
      · omega
      · have := ih hk
        omega
  exact ⟨(h.markers i hi t ht).1,
    Nat.le_trans (term_totalDegree_le_incidenceMaxTotalDegree s i t ht) (Nat.le_trans (aux _ _ hm) hb)⟩

private theorem zeroCap_product (w a : Nat) (xs : List α) (g : α → Poly)
    (hg : ∀ z ∈ xs, DegreeBounds w a 0 0 (g z)) :
    DegreeBounds w a 0 0 (product w (xs.map g)) := by
  have hp := degreeBounds_product_map w a xs g (fun _ => 0) (fun _ => 0) hg
  simpa only [GIR.FiniteSums.sum_map_zero] using hp

private theorem zeroCap_linear (s : Scheme I H) (h : SchemeValid s n 0 f)
    (eta : H) (axis : Nat) (remote : Bool) (i : I) (hi : i ∈ s.incidences)
    (x : Nat → Bool) : DegreeBounds s.width axis 0 0 (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearPart linearWith
  apply GIR.foldl_preserves (DegreeBounds s.width axis 0 0) _ (s.terms i)
  · cases remote
    · exact degreeBounds_scalar _ _ _
    · exact degreeBounds_nil _ _ _ _
  · intro p t ht hp
    change DegreeBounds s.width axis 0 0
      (if (t.degree[axis]! != 0) == remote && x t.varId then insertTerm t.degree t.coefficient p else p)
    split
    · have hz := zeroCap_term s h i hi t ht
      exact storedExponentsSatisfy_insert _ _ _ ⟨hz.1,hz.2,fun _ => Nat.zero_le _⟩ hp
    · exact hp

private theorem zeroCap_clause (s : Scheme I H) (h : SchemeValid s n 0 f)
    (eta : H) (axis row : Nat) (selected : List (I × Bool)) (x : Nat → Bool)
    (hs : ∀ z ∈ selected, z.1 ∈ s.incidences) :
    DegreeBounds s.width axis 0 0 (schemeClausePart s eta axis row selected x) := by
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let g := clauseFactorWith sparseAlgebra s eta axis x
  have hg : ∀ z ∈ ins, DegreeBounds s.width axis 0 0 (g z) := by
    intro z hz
    rcases z with ⟨i,b⟩
    have hi := hs (i,b) (List.mem_filter.mp hz).1
    cases b
    · have hl := zeroCap_linear s h eta axis false i hi x
      change DegreeBounds s.width axis 0 0
        (if s.positive i then add (scalar s.width 1) (neg (schemeLinearPart s eta axis false i x)) else schemeLinearPart s eta axis false i x)
      split
      · exact degreeBounds_add _ _ (degreeBounds_scalar _ _ _) (degreeBounds_neg _ hl)
      · exact hl
    · exact degreeBounds_scalar _ _ _
  have hp := degreeBounds_neg _ (zeroCap_product s.width axis ins g hg)
  change DegreeBounds s.width axis 0 0
    (if ins.any Prod.snd then neg (product s.width (ins.map g)) else
      add (scalar s.width 1) (neg (product s.width (ins.map g))))
  split
  · exact hp
  · exact degreeBounds_add _ _ (degreeBounds_scalar _ _ _) hp

theorem schemeContractProduct_zeroCap (s : Scheme I H) (h : SchemeValid s n 0 f)
    (eta gamma : H) (axis : Nat) (m : Mask) (_hm : m.length = s.incidences.length) :
    DegreeBounds s.width axis 0 0
      (product s.width ((List.range s.colors).map fun c =>
        schemeClusterSum s eta gamma axis c (s.incidences.zip m))) := by
  let selected := s.incidences.zip m
  have hs : ∀ z ∈ selected, z.1 ∈ s.incidences := by
    intro z hz
    exact (List.of_mem_zip hz).1
  apply zeroCap_product
  intro color _
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color
  let remotes := clusterSelectedRemoteIncidences s axis color selected
  let assignment := fun bits j => (vars.zip bits).any (fun (v,b) => v == j && b)
  let g := fun bits => product s.width ((rows.map fun i => schemeClausePart s eta axis i selected (assignment bits)) ++
    (remotes.map fun z => schemeLinearPart s eta axis true z.1 (assignment bits)))
  change DegreeBounds s.width axis 0 0 ((words vars.length).foldl
    (fun p bits => if s.localChecks eta gamma axis color (assignment bits) then add p (g bits) else p) [])
  apply degreeBounds_fold_add_if _ _ _ _ _ _ _ _ (degreeBounds_nil _ _ _ _)
  intro bits _
  have hp := degreeBounds_product_append s.width axis rows remotes _ _
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun i _ => zeroCap_clause s h eta axis i selected (assignment bits) hs)
    (fun z hz => zeroCap_linear s h eta axis true z.1 (hs z (List.mem_filter.mp hz).1) (assignment bits))
  simpa only [GIR.FiniteSums.sum_map_zero,Nat.zero_add] using hp

/-- Every contraction at a later axis vanishes under the existing
zero-cap scheme contract, regardless of the enumerated advice pair. -/
theorem schemeContract_zero_cap_later_axis (s : Scheme I H)
    (h : SchemeValid s n 0 f) (eta gamma : H) (axis : Nat) (m : Mask)
    (_ha : axis < s.width) (hpos : 0 < axis)
    (hm : m.length = s.incidences.length) :
    schemeContract s eta gamma axis 0 m = 0 := by
  have hd := schemeContractProduct_zeroCap s h eta gamma axis m hm
  have hz := zeroCap_ownedSum h.width_pos hd
  simpa [schemeContract_unfold, ownedSum, show axis ≠ 0 by omega] using hz

#print axioms zero_degree_owner
#print axioms zeroCap_ownedSum
#print axioms schemeContract_zero_cap_later_axis
end GIR.Counting
