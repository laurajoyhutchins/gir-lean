import GIR.Algebra.DegreeBounds
import GIR.Algebra.OwnershipPartition
import GIR.Counting.Algorithm
import GIR.Scheme.Contract
import GIR.Foundations.FiniteSums

/-! Total-degree upper bounds and selected-axis lower bounds through the actual
    decoder, clause, cluster and contraction operations. Incidence occurrences
    are charged exactly once, including repeated entries. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-! Incidence and split-decoder bounds. -/

/-- The same incidence budget appearing in the scheme's admission contract. -/
def incidenceMaxTotalDegree (s : Scheme I H) (i : I) : Nat :=
  ((s.terms i).map fun t => t.degree.sum).foldl max 0

private theorem foldl_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem foldl_max_mem (xs : List Nat) (a v : Nat) (hv : v ∈ xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.le_trans (Nat.le_max_right a v) (foldl_max_ge xs _)
    · exact ih (max a x) hv

theorem term_totalDegree_le_incidenceMaxTotalDegree (s : Scheme I H) (i : I) (t : LinearTerm)
    (ht : t ∈ s.terms i) : t.degree.sum ≤ incidenceMaxTotalDegree s i :=
  foldl_max_mem _ _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- Every remote term contributes at least one degree on the chosen axis.
The split implementation tests nonzero markers, so this lower bound does
not need binary marker faithfulness; exact equality to one is stronger. -/
theorem schemeLinearPart_degreeBounds (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool)
    (hw : ∀ t ∈ s.terms i, t.degree.length = s.width) :
    DegreeBounds s.width axis (incidenceMaxTotalDegree s i) (if remote then 1 else 0)
      (schemeLinearPart s eta axis remote i x) := by
  let hi := incidenceMaxTotalDegree s i
  let lo : Nat := if remote then 1 else 0
  have hterms : ∀ t ∈ s.terms i, t.degree.length = s.width ∧ t.degree.sum ≤ hi :=
    fun t ht => ⟨hw t ht,term_totalDegree_le_incidenceMaxTotalDegree s i t ht⟩
  have aux (ts : List LinearTerm) (acc : Poly)
      (ht : ∀ t ∈ ts, t.degree.length = s.width ∧ t.degree.sum ≤ hi)
      (ha : DegreeBounds s.width axis hi lo acc) :
      DegreeBounds s.width axis hi lo (ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) acc) := by
    induction ts generalizing acc with
    | nil => exact ha
    | cons t ts ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun v hv => ht v (by simp [hv]))
      split
      · rename_i h
        have hb := ht t (by simp)
        apply storedExponentsSatisfy_insert _ _ _ _ ha
        refine ⟨hb.1,hb.2,?_⟩
        intro _
        cases hr : remote
        · simp [lo,hr]
        · have hn : t.degree[axis]! ≠ 0 := by simpa [hr] using (Bool.and_eq_true_iff.mp h).1
          simp only [lo,hr,ite_true]; exact Nat.one_le_iff_ne_zero.mpr hn
      · exact ha
  unfold schemeLinearPart
  dsimp only
  apply aux _ _ hterms
  cases hr : remote
  · simpa [lo,hr] using degreeBounds_mono (degreeBounds_scalar s.width axis (s.adviceConstant eta i)) (Nat.zero_le hi) (Nat.le_refl 0)
  · simpa [scalar,insertTerm,hr,lo] using degreeBounds_nil s.width axis hi 1

#print axioms term_totalDegree_le_incidenceMaxTotalDegree
#print axioms schemeLinearPart_degreeBounds


/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev incidenceDegreeBudget := @incidenceMaxTotalDegree
abbrev incidenceDegreeBudget_le := @term_totalDegree_le_incidenceMaxTotalDegree
abbrev schemeLinearPart_degreeWindow := @schemeLinearPart_degreeBounds

/-! Clause and cluster accounting. -/

private theorem window_product_map (w a : Nat) (xs : List α)
    (f : α → Poly) (hi lo : α → Nat)
    (h : ∀ x ∈ xs, DegreeBounds w a (hi x) (lo x) (f x)) :
    DegreeBounds w a (xs.map hi).sum (xs.map lo).sum (product w (xs.map f)) := by
  let fs := xs.map fun x => (f x, hi x, lo x)
  have hf : ∀ t ∈ fs, DegreeBounds w a t.2.1 t.2.2 t.1 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact h x hx
  simpa [fs,List.map_map,Function.comp_def] using degreeBounds_product w a fs hf

def unselectedIncidenceDegree (s : Scheme I H) (z : I × Bool) : Nat :=
  if z.2 then 0 else incidenceMaxTotalDegree s z.1

def selectedIncidenceDegree (s : Scheme I H) (z : I × Bool) : Nat :=
  if z.2 then incidenceMaxTotalDegree s z.1 else 0

def clauseIncidenceChoices (s : Scheme I H) (row : Nat) (selected : List (I × Bool)) :=
  selected.filter (fun e => (s.edge e.1).1 == row)

def clauseDegreeBound (s : Scheme I H) (row : Nat) (selected : List (I × Bool)) : Nat :=
  ((clauseIncidenceChoices s row selected).map (unselectedIncidenceDegree s)).sum

/-- Selected incidences contribute only a scalar in their clause, so their
    degree budget is not charged twice when their remote factor is multiplied. -/
theorem schemeClausePart_degreeBounds (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool)
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    DegreeBounds s.width axis (clauseDegreeBound s row selected) 0
      (schemeClausePart s eta axis row selected x) := by
  let ins := clauseIncidenceChoices s row selected
  let f : I × Bool → Poly := fun (i,b) =>
    if b then scalar s.width (if s.positive i then -1 else 1) else
      let l := schemeLinearPart s eta axis false i x
      if s.positive i then add (scalar s.width 1) (neg l) else l
  have hf : ∀ z ∈ ins, DegreeBounds s.width axis (unselectedIncidenceDegree s z) 0 (f z) := by
    intro z hz
    rcases z with ⟨i,b⟩
    have hm := (List.mem_filter.mp hz).1
    cases b with
    | true => simpa [f,unselectedIncidenceDegree] using degreeBounds_scalar s.width axis (if s.positive i then -1 else 1)
    | false =>
      have hl := schemeLinearPart_degreeBounds s eta axis false i x (hw (i,false) hm)
      have hl' : DegreeBounds s.width axis (incidenceMaxTotalDegree s i) 0 (schemeLinearPart s eta axis false i x) := hl
      simp only [f,unselectedIncidenceDegree,Bool.false_eq_true,ite_false]
      split
      · exact degreeBounds_add _ _ (degreeBounds_mono (degreeBounds_scalar s.width axis 1) (Nat.zero_le _) (Nat.le_refl _)) (degreeBounds_neg _ hl')
      · exact hl'
  have hp := window_product_map s.width axis ins f (unselectedIncidenceDegree s) (fun _ => 0) hf
  rw [GIR.FiniteSums.sum_map_zero] at hp
  have hn := degreeBounds_neg _ hp
  change DegreeBounds s.width axis (ins.map (unselectedIncidenceDegree s)).sum 0
    (if ins.any Prod.snd then neg (product s.width (ins.map f)) else
      add (scalar s.width 1) (neg (product s.width (ins.map f))))
  split
  · exact hn
  · exact degreeBounds_add _ _ (degreeBounds_mono (degreeBounds_scalar s.width axis 1) (Nat.zero_le _) (Nat.le_refl _)) hn

def clusterPredicateRows (s : Scheme I H) (axis color : Nat) : List Nat :=
  (List.range s.predicates.length).filter fun i => s.predicates[i]![axis]! == color

def clusterSelectedRemoteIncidences (s : Scheme I H) (axis color : Nat) (selected : List (I × Bool)) :=
  selected.filter fun (i,b) => b && s.variables[(s.edge i).2]![axis]! == color

def clusterDegreeBound (s : Scheme I H) (axis color : Nat) (selected : List (I × Bool)) : Nat :=
  ((clusterPredicateRows s axis color).map fun row => clauseDegreeBound s row selected).sum +
    ((clusterSelectedRemoteIncidences s axis color selected).map fun z => incidenceMaxTotalDegree s z.1).sum

private theorem sum_one_map (xs : List α) : (xs.map fun _ => (1 : Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- Product window for heterogeneous clause and remote lists. -/
private theorem window_product_two (w a : Nat) (ps : List α) (qs : List β)
    (f : α → Poly) (g : β → Poly) (hi lo : α → Nat) (hj lj : β → Nat)
    (hp : ∀ x ∈ ps, DegreeBounds w a (hi x) (lo x) (f x))
    (hq : ∀ x ∈ qs, DegreeBounds w a (hj x) (lj x) (g x)) :
    DegreeBounds w a ((ps.map hi).sum + (qs.map hj).sum)
      ((ps.map lo).sum + (qs.map lj).sum) (product w (ps.map f ++ qs.map g)) := by
  let fs := (ps.map fun x => (f x,hi x,lo x)) ++ (qs.map fun x => (g x,hj x,lj x))
  have h : ∀ t ∈ fs, DegreeBounds w a t.2.1 t.2.2 t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact hp x hx
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact hq x hx
  simpa [fs,List.map_map,Function.comp_def] using degreeBounds_product w a fs h

/-- Local assignment summation does not change the degree window. -/
theorem schemeClusterSum_degreeBounds (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool))
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width) :
    DegreeBounds s.width axis (clusterDegreeBound s axis color selected)
      (clusterSelectedRemoteIncidences s axis color selected).length
      (schemeClusterSum s eta gamma axis color selected) := by
  let vars := (List.range s.variables.length).filter fun j => s.variables[j]![axis]! == color
  let rows := clusterPredicateRows s axis color
  let remotes := clusterSelectedRemoteIncidences s axis color selected
  let assignment := fun bits j => (vars.zip bits).any (fun (v,b) => v == j && b)
  let f := fun bits => product s.width ((rows.map fun i => schemeClausePart s eta axis i selected (assignment bits)) ++
      (remotes.map fun z => schemeLinearPart s eta axis true z.1 (assignment bits)))
  let ok := fun bits => s.localChecks eta gamma axis color (assignment bits)
  change DegreeBounds s.width axis (clusterDegreeBound s axis color selected) remotes.length
    ((words vars.length).foldl (fun p bits => if ok bits then add p (f bits) else p) [])
  apply degreeBounds_fold_add_if _ _ _ _ _ _ _ _ (degreeBounds_nil _ _ _ _)
  intro bits _
  have hp : ∀ i ∈ rows, DegreeBounds s.width axis (clauseDegreeBound s i selected) 0
      (schemeClausePart s eta axis i selected (assignment bits)) :=
    fun i _ => schemeClausePart_degreeBounds s eta axis i selected (assignment bits) hw
  have hq : ∀ z ∈ remotes, DegreeBounds s.width axis (incidenceMaxTotalDegree s z.1) 1
      (schemeLinearPart s eta axis true z.1 (assignment bits)) := by
    intro z hz
    exact schemeLinearPart_degreeBounds s eta axis true z.1 (assignment bits) (hw z (List.mem_filter.mp hz).1)
  have h := window_product_two s.width axis rows remotes _ _ (fun i => clauseDegreeBound s i selected)
    (fun _ => 0) (fun z => incidenceMaxTotalDegree s z.1) (fun _ => 1) hp hq
  rw [GIR.FiniteSums.sum_map_zero,sum_one_map,Nat.zero_add] at h
  exact h

private theorem sum_partition (xs : List α) (ks : List Nat) (key : α → Nat)
    (f : α → Nat) (hn : ks.Nodup) (hm : ∀ x ∈ xs, key x ∈ ks) :
    (ks.map fun j => ((xs.filter fun x => key x == j).map f).sum).sum = (xs.map f).sum := by
  simpa using GIR.FiniteSums.sum_partition xs ks (fun x => some (key x)) f hn
    (fun x hx => ⟨key x, hm x hx, rfl⟩)

private theorem sum_filter_remote (xs : List (I × Bool)) (s : Scheme I H) :
    ((xs.filter Prod.snd).map fun z => incidenceMaxTotalDegree s z.1).sum =
      (xs.map (selectedIncidenceDegree s)).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih => rcases z with ⟨i,b⟩; cases b <;> simp [selectedIncidenceDegree,ih]

private theorem sum_budget_split (xs : List (I × Bool)) (s : Scheme I H) :
    (xs.map (unselectedIncidenceDegree s)).sum + (xs.map (selectedIncidenceDegree s)).sum =
      (xs.map fun z => incidenceMaxTotalDegree s z.1).sum := by
  rw [← GIR.FiniteSums.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro z _
  rcases z with ⟨i,b⟩
  cases b <;> simp [unselectedIncidenceDegree,selectedIncidenceDegree]

private theorem sum_cluster_budget (s : Scheme I H) (axis : Nat) (xs : List (I × Bool))
    (hr : ∀ z ∈ xs, (s.edge z.1).1 < s.predicates.length)
    (hc : ∀ row < s.predicates.length, s.predicates[row]![axis]! < s.colors)
    (hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map fun c => clusterDegreeBound s axis c xs).sum =
      (xs.map fun z => incidenceMaxTotalDegree s z.1).sum := by
  unfold clusterDegreeBound clusterPredicateRows
  rw [GIR.FiniteSums.sum_map_add]
  rw [sum_partition (List.range s.predicates.length) (List.range s.colors)
    (fun row => s.predicates[row]![axis]!) (fun row => clauseDegreeBound s row xs)
    List.nodup_range (fun row h => List.mem_range.mpr (hc row (List.mem_range.mp h)))]
  unfold clauseDegreeBound clauseIncidenceChoices
  rw [sum_partition xs (List.range s.predicates.length) (fun z => (s.edge z.1).1)
    (unselectedIncidenceDegree s) List.nodup_range (fun z hz => List.mem_range.mpr (hr z hz))]
  have he : (List.range s.colors).map (fun c => ((clusterSelectedRemoteIncidences s axis c xs).map fun z => incidenceMaxTotalDegree s z.1).sum) =
      (List.range s.colors).map (fun c => (((xs.filter Prod.snd).filter fun z => s.variables[(s.edge z.1).2]![axis]! == c).map fun z => incidenceMaxTotalDegree s z.1).sum) := by
    apply List.map_congr_left
    intro c _
    simp only [clusterSelectedRemoteIncidences,List.filter_filter]
    congr 3
    funext z
    rcases z with ⟨i,b⟩
    simp [Bool.and_comm]
  rw [he,sum_partition (xs.filter Prod.snd) (List.range s.colors)
    (fun z => s.variables[(s.edge z.1).2]![axis]!) (fun z => incidenceMaxTotalDegree s z.1)
    List.nodup_range (fun z hz => List.mem_range.mpr (hv z (List.mem_filter.mp hz).1)),sum_filter_remote,sum_budget_split]

private theorem sum_cluster_remote_count (s : Scheme I H) (axis : Nat) (xs : List (I × Bool))
    (hv : ∀ z ∈ xs, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map fun c => (clusterSelectedRemoteIncidences s axis c xs).length).sum =
      (xs.filter Prod.snd).length := by
  have he : (List.range s.colors).map (fun c => (clusterSelectedRemoteIncidences s axis c xs).length) =
      (List.range s.colors).map (fun c => (((xs.filter Prod.snd).filter fun z => s.variables[(s.edge z.1).2]![axis]! == c).map fun _ => 1).sum) := by
    apply List.map_congr_left
    intro c _
    rw [sum_one_map]
    congr 1
    simp only [clusterSelectedRemoteIncidences,List.filter_filter]
    congr 1
    funext z
    rcases z with ⟨i,b⟩
    simp [Bool.and_comm]
  rw [he,sum_partition (xs.filter Prod.snd) (List.range s.colors)
    (fun z => s.variables[(s.edge z.1).2]![axis]!) (fun _ => 1)
    List.nodup_range (fun z hz => List.mem_range.mpr (hv z (List.mem_filter.mp hz).1)),sum_one_map]

/-- The actual product over all clusters charges each incidence budget once
and each selected remote occurrence once, without distinctness assumptions. -/
theorem schemeContractProduct_degreeBounds (s : Scheme I H) (eta gamma : H) (axis : Nat)
    (selected : List (I × Bool))
    (hw : ∀ z ∈ selected, ∀ t ∈ s.terms z.1, t.degree.length = s.width)
    (hr : ∀ z ∈ selected, (s.edge z.1).1 < s.predicates.length)
    (hc : ∀ row < s.predicates.length, s.predicates[row]![axis]! < s.colors)
    (hv : ∀ z ∈ selected, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    DegreeBounds s.width axis (selected.map fun z => incidenceMaxTotalDegree s z.1).sum
      (selected.filter Prod.snd).length
      (product s.width ((List.range s.colors).map fun color => schemeClusterSum s eta gamma axis color selected)) := by
  have h := window_product_map s.width axis (List.range s.colors)
    (fun color => schemeClusterSum s eta gamma axis color selected)
    (fun color => clusterDegreeBound s axis color selected)
    (fun color => (clusterSelectedRemoteIncidences s axis color selected).length)
    (fun color _ => schemeClusterSum_degreeBounds s eta gamma axis color selected hw)
  rw [sum_cluster_budget s axis selected hr hc hv,sum_cluster_remote_count s axis selected hv] at h
  exact h

#print axioms schemeClausePart_degreeBounds
#print axioms schemeClusterSum_degreeBounds
#print axioms schemeContractProduct_degreeBounds

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev localBudget := @unselectedIncidenceDegree
abbrev remoteBudget := @selectedIncidenceDegree
abbrev clauseEntries := @clauseIncidenceChoices
abbrev clauseBudget := @clauseDegreeBound
abbrev schemeClausePart_degreeWindow := @schemeClausePart_degreeBounds
abbrev clusterRows := @clusterPredicateRows
abbrev clusterRemotes := @clusterSelectedRemoteIncidences
abbrev clusterBudget := @clusterDegreeBound
abbrev schemeClusterSum_degreeWindow := @schemeClusterSum_degreeBounds
abbrev schemeContractProduct_degreeWindow := @schemeContractProduct_degreeBounds

/-! Discharge the degree bounds from scheme validity. -/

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
theorem schemeContractProduct_degreeBounds_of_valid (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) :
    DegreeBounds s.width axis (s.width * cap) (weight m)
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
  have hd := schemeContractProduct_degreeBounds s eta gamma axis xs hw hr hc hv
  have hbudget : (xs.map fun z => incidenceMaxTotalDegree s z.1).sum ≤ s.width * cap := by
    have he : xs.map (fun z => incidenceMaxTotalDegree s z.1) = s.incidences.map (incidenceMaxTotalDegree s) := by
      rw [← List.map_fst_zip (l₁ := s.incidences) (l₂ := m) (Nat.le_of_eq hm.symm),List.map_map]
      rfl
    rw [he]
    exact h.degreeBudget
  have hcount : (xs.filter Prod.snd).length = weight m := zip_selected_count s.incidences m hm
  rw [hcount] at hd
  exact degreeBounds_mono hd hbudget (Nat.le_refl _)

/-- Omitted full-width selections make exactly zero contribution, for every
    advice pair and valid axis, even without any cancellation hypothesis. -/
theorem schemeContract_eq_zero_of_weight_gt_cap (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) (hc : cap < weight m) :
    schemeContract s eta gamma axis cap m = 0 := by
  have hd := schemeContractProduct_degreeBounds_of_valid s h eta gamma axis m ha hm
  unfold schemeContract
  dsimp only
  rw [ownerFilter_eq_nil_of_axisDegree_gt_cap hd ha hc]
  rfl

#print axioms schemeContractProduct_degreeBounds_of_valid
#print axioms schemeContract_eq_zero_of_weight_gt_cap

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev schemeValid_contract_degreeWindow := @schemeContractProduct_degreeBounds_of_valid
abbrev schemeContract_highWeight_zero := @schemeContract_eq_zero_of_weight_gt_cap

/-! Ownership partition of the actual contraction product. -/

theorem schemeContractProduct_ownerPartition_of_valid (s : Scheme I H) (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hm : m.length = s.incidences.length) :
    let p := product s.width ((List.range s.colors).map fun c =>
      schemeClusterSum s eta gamma axis c (s.incidences.zip m))
    ((List.range s.width).map fun i =>
      ((p.filter fun (e,_) => owner cap e == some i).map Prod.snd).sum).sum = atOne p :=
  sum_ownedCoefficients_eq_atOne_of_degreeBounds (schemeContractProduct_degreeBounds_of_valid s h eta gamma axis m ha hm) h.width_pos

#print axioms schemeContractProduct_ownerPartition_of_valid

/-! Compatibility names for active dependent milestones. Use canonical names in new proofs. -/
abbrev schemeValid_contract_owner_partition := @schemeContractProduct_ownerPartition_of_valid

end GIR.Counting
