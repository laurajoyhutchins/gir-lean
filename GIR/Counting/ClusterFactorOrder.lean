import GIR.Counting.FactorOrder
import GIR.Counting.GlobalContraction

/-! Relate the actual cluster order to a single occurrence-preserving
list of clause factors and selected remote factors. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval ClusterEnumeration

private theorem filter_tag_map (xs : List α) (key : α → Nat) (p : α → Poly) (c : Nat) :
    ((xs.map fun a => (key a,p a)).filter fun a => a.1 == c).map Prod.snd =
      (xs.filter fun a => key a == c).map p := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.filter_cons]
    cases h : key a == c <;> simp [h,ih]

def rowFactors (s : Scheme I H) (eta : H) (axis : Nat) (selected : List (I × Bool))
    (x : Nat → Bool) : List (Nat × Poly) :=
  (List.range s.predicates.length).map fun row =>
    (s.predicates[row]![axis]!,schemeClausePart s eta axis row selected x)

def remoteFactors (s : Scheme I H) (eta : H) (axis : Nat) (selected : List (I × Bool))
    (x : Nat → Bool) : List (Nat × Poly) :=
  (selected.filter Prod.snd).map fun z =>
    (s.variables[(s.edge z.1).2]![axis]!,schemeLinearPart s eta axis true z.1 x)

def coloredFactors (s : Scheme I H) (eta : H) (axis : Nat) (selected : List (I × Bool))
    (x : Nat → Bool) : List (Nat × Poly) :=
  rowFactors s eta axis selected x ++ remoteFactors s eta axis selected x

def flatSelectedProduct (s : Scheme I H) (eta : H) (axis : Nat) (selected : List (I × Bool))
    (x : Nat → Bool) : Poly :=
  product s.width ((coloredFactors s eta axis selected x).map Prod.snd)

theorem uncheckedFactor_bucket (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    uncheckedFactor s eta axis color selected x =
      product s.width (((coloredFactors s eta axis selected x).filter fun z => z.1 == color).map Prod.snd) := by
  unfold uncheckedFactor coloredFactors rowFactors remoteFactors
  rw [List.filter_append,List.map_append,filter_tag_map,filter_tag_map,List.filter_filter]
  simp only [Bool.and_comm]

theorem clausePart_width (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis row : Nat) (selected : List (I × Bool))
    (x : Nat → Bool) (hs : ∀ z ∈ selected, z.1 ∈ s.incidences) :
    WidthOK s.width (schemeClausePart s eta axis row selected x) := by
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  have hw : WidthOK s.width (product s.width (ins.map (selectedLocal s eta axis x))) := by
    apply width_product
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    have hi := hs z (List.mem_filter.mp hz).1
    unfold selectedLocal
    split
    · exact width_scalar _ _
    · dsimp only
      split
      · exact width_add _ _ _ (width_scalar _ _) (width_neg _ _ (width_linearPart s n cap f h eta axis false z.1 hi x))
      · exact width_linearPart s n cap f h eta axis false z.1 hi x
  change WidthOK s.width (if ins.any Prod.snd then neg (product s.width (ins.map (selectedLocal s eta axis x)))
      else add (scalar s.width 1) (neg (product s.width (ins.map (selectedLocal s eta axis x)))))
  split
  · exact width_neg _ _ hw
  · exact width_add _ _ _ (width_scalar _ _) (width_neg _ _ hw)

private theorem rowColor_bound (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis row : Nat) (ha : axis < s.width) (hr : row < s.predicates.length) :
    s.predicates[row]![axis]! < s.colors := by
  have hm : s.predicates[row]! ∈ s.predicates := by
    rw [getElem!_pos s.predicates row hr]
    exact List.getElem_mem hr
  have hv := h.addresses _ (List.mem_append_right _ hm)
  have hi : axis < (s.predicates[row]!).length := by omega
  rw [getElem!_pos (s.predicates[row]!) axis hi]
  exact hv.2 _ (List.getElem_mem hi)

private theorem coloredFactors_valid (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (ha : axis < s.width)
    (selected : List (I × Bool)) (x : Nat → Bool) (hs : ∀ z ∈ selected, z.1 ∈ s.incidences) :
    ∀ z ∈ coloredFactors s eta axis selected x, z.1 < s.colors ∧ WidthOK s.width z.2 := by
  intro z hz
  rcases List.mem_append.mp hz with hr | hr
  · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    exact ⟨rowColor_bound s n cap f h axis row ha (List.mem_range.mp hrow),
      clausePart_width s n cap f h eta axis row selected x hs⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have hinc := hs i (List.mem_filter.mp hi).1
    have hj : (s.edge i.1).2 < s.variables.length := by
      rw [h.dimensions.1]
      exact (h.endpoints i.1 hinc).2
    exact ⟨schemeClusterColor_bound s n cap f h axis _ ha hj,
      width_linearPart s n cap f h eta axis true i.1 hinc x⟩

/-- The exact product of the actual unchecked cluster factors agrees
coefficientwise with the ungrouped list, even if factor occurrences repeat. -/
theorem clusterProduct_equiv_ungroupedProduct (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (ha : axis < s.width)
    (selected : List (I × Bool)) (x : Nat → Bool) (hs : ∀ z ∈ selected, z.1 ∈ s.incidences) :
    PolyEq (product s.width ((List.range s.colors).map fun c =>
      uncheckedFactor s eta axis c selected x)) (flatSelectedProduct s eta axis selected x) := by
  let fs := coloredFactors s eta axis selected x
  let cs := List.range s.colors
  let groups := cs.map fun c => (fs.filter fun z => z.1 == c).map Prod.snd
  have hv := coloredFactors_valid s n cap f h eta axis ha selected x hs
  have hg : ∀ ps ∈ groups, ∀ q ∈ ps, WidthOK s.width q := by
    intro ps hp q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact (hv z (List.mem_filter.mp hz).1).2
  have hp := (groupByKey_perm_of_coverage Prod.fst cs fs List.nodup_range
      (fun z hz => List.mem_range.mpr (hv z hz).1)).map Prod.snd
  have he : groups.flatten = (cs.flatMap fun c => fs.filter fun z => z.1 == c).map Prod.snd := by
    unfold groups
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [List.flatMap_cons,List.map_append,ih]
  have hperm : groups.flatten.Perm (fs.map Prod.snd) := he ▸ hp
  have he' : ((List.range s.colors).map fun c => uncheckedFactor s eta axis c selected x) =
      groups.map (product s.width) := by
    unfold groups cs
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact uncheckedFactor_bucket s eta axis c selected x
  rw [he']
  apply polyEq_trans (polyEq_symm (product_flatten s.width groups hg))
  exact fold_product_perm hperm (scalar s.width 1)

theorem zip_left_mem (xs : List α) (ys : List β) (z : α × β)
    (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; simp
      · exact List.mem_cons_of_mem _ (ih ys h)

theorem globalUnchecked_equiv_ungroupedProduct (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (ha : axis < s.width)
    (selection : Mask) (x : Nat → Bool) :
    PolyEq (globalUnchecked s eta axis selection x)
      (flatSelectedProduct s eta axis (s.incidences.zip selection) x) :=
  clusterProduct_equiv_ungroupedProduct s n cap f h eta axis ha _ x (fun z hz => zip_left_mem _ _ z hz)

#print axioms uncheckedFactor_bucket
#print axioms clusterProduct_equiv_ungroupedProduct
#print axioms globalUnchecked_equiv_ungroupedProduct

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev clusterProduct_flat := @clusterProduct_equiv_ungroupedProduct
abbrev globalUnchecked_flat := @globalUnchecked_equiv_ungroupedProduct


end GIR.Counting.MarkedExpansion
