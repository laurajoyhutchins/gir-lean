import GIR.Counting.WholeInputExpansion

/-! Final coefficientwise connection of the reference to the actual
unchecked cluster product, with occurrence multiplicity intact. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval ClusterEnumeration

private theorem remote_filterMap (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) :
    zs.filterMap (selectedRemote s eta axis x) =
      (zs.filter Prod.snd).map (fun z => schemeLinearPart s eta axis true z.1 x) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases hb : z.2 <;> simp [selectedRemote,hb,ih]

def rowRemoteFactors (s : Scheme I H) (eta : H) (axis row : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) : List Poly :=
  (zs.filter fun z => (s.edge z.1).1 == row).filterMap (selectedRemote s eta axis x)

private theorem rowRemoteFactors_filter (s : Scheme I H) (eta : H) (axis row : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) :
    rowRemoteFactors s eta axis row x zs =
      ((zs.filter Prod.snd).filter fun z => (s.edge z.1).1 == row).map
        (fun z => schemeLinearPart s eta axis true z.1 x) := by
  unfold rowRemoteFactors
  rw [remote_filterMap]
  simp only [List.filter_filter,Bool.and_comm]

/-- The per-row remote factors flatten to exactly the selected incidence
occurrences, including equal incidence values at distinct positions. -/
theorem rowRemoteProduct_equiv_incidenceProduct (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) (hs : ∀ z ∈ zs, z.1 ∈ s.incidences) :
    PolyEq (product s.width ((List.range s.predicates.length).map fun row =>
      product s.width (rowRemoteFactors s eta axis row x zs)))
      (product s.width ((zs.filter Prod.snd).map fun z => schemeLinearPart s eta axis true z.1 x)) := by
  let cs := List.range s.predicates.length
  let ts := zs.filter Prod.snd
  let key := fun z : I × Bool => (s.edge z.1).1
  let p := fun z : I × Bool => schemeLinearPart s eta axis true z.1 x
  let groups := cs.map fun row => (ts.filter fun z => key z == row).map p
  have he : (cs.map fun row => product s.width (rowRemoteFactors s eta axis row x zs)) =
      groups.map (product s.width) := by
    unfold groups
    rw [List.map_map]
    apply List.map_congr_left
    intro row _
    rw [rowRemoteFactors_filter] <;> rfl
  have hw : ∀ ps ∈ groups, ∀ q ∈ ps, WidthOK s.width q := by
    intro ps hp q hq
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact width_linearPart s n cap f h eta axis true z.1 (hs z (List.mem_filter.mp (List.mem_filter.mp hz).1).1) x
  have hp := (groupByKey_perm_of_coverage key cs ts List.nodup_range (fun z hz =>
    List.mem_range.mpr (by rw [h.dimensions.2]; exact (h.endpoints z.1 (hs z (List.mem_filter.mp hz).1)).1))).map p
  have hflat : groups.flatten = (cs.flatMap fun row => ts.filter fun z => key z == row).map p := by
    unfold groups
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [List.flatMap_cons,List.map_append,ih]
  have hperm : groups.flatten.Perm (ts.map p) := hflat ▸ hp
  change PolyEq (product s.width (cs.map fun row => product s.width (rowRemoteFactors s eta axis row x zs)))
      (product s.width (ts.map p))
  rw [he]
  exact polyEq_trans (polyEq_symm (product_flatten s.width groups hw))
    (fold_product_perm hperm (scalar s.width 1))

/-- All selected rows factor into the actual clause parts and remote
factors, without changing their total marked coefficient contribution. -/
theorem selectedRowsProduct_equiv_ungroupedProduct (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) (hs : ∀ z ∈ zs, z.1 ∈ s.incidences) :
    PolyEq (selectedRowsProduct s eta axis x zs) (flatSelectedProduct s eta axis zs x) := by
  let cs := List.range s.predicates.length
  let l := fun row => schemeClausePart s eta axis row zs x
  let r := fun row => product s.width (rowRemoteFactors s eta axis row x zs)
  let pairs := cs.map fun row => (l row,some (r row))
  let remotes := (zs.filter Prod.snd).map fun z => schemeLinearPart s eta axis true z.1 x
  have hsplit : PolyEq (selectedRowsProduct s eta axis x zs)
      (product s.width (pairs.map combinedFactor)) := by
    unfold selectedRowsProduct pairs
    rw [List.map_map]
    apply product_map_congr
    intro row _
    exact selectedClause_equiv_local_mul_remote s n cap f h eta axis row zs x hs
  have hreg := product_optionalFactors_equiv_separated s.width pairs
  have hfst : pairs.map Prod.fst = cs.map l := by
    unfold pairs
    rw [List.map_map] <;> rfl
  have hsnd : pairs.filterMap Prod.snd = cs.map r := by
    unfold pairs
    rw [List.filterMap_map]
    change cs.filterMap (some ∘ r) = _
    rw [List.filterMap_eq_map]
  have hreg' : PolyEq (product s.width (pairs.map combinedFactor))
      (mul (product s.width (cs.map l)) (product s.width (cs.map r))) := by
    rw [hfst,hsnd] at hreg
    exact hreg
  have hr : PolyEq (product s.width (cs.map r)) (product s.width remotes) :=
    rowRemoteProduct_equiv_incidenceProduct s n cap f h eta axis x zs hs
  have hl : WidthOK s.width (product s.width (cs.map l)) := by
    apply width_product
    intro q hq
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hq
    exact clausePart_width s n cap f h eta axis row zs x hs
  have hflat : flatSelectedProduct s eta axis zs x =
      remotes.foldl mul (product s.width (cs.map l)) := by
    unfold flatSelectedProduct coloredFactors rowFactors remoteFactors product
    simp only [List.map_append,List.map_map,Function.comp_def,Prod.snd,List.foldl_append] <;> rfl
  apply polyEq_trans hsplit
  apply polyEq_trans hreg'
  apply polyEq_trans (polyEq_mul (polyEq_refl _) hr)
  rw [hflat]
  exact polyEq_symm (fold_product s.width remotes _ hl)

/-- Entire marked reference equals the sum of actual unchecked geographic
products for every full-width occurrence selection. No owner filter or
weight truncation is imposed here; those are separate obligations. -/
theorem markedReference_equiv_sum_globalUnchecked (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (ha : axis < s.width)
    (x : Nat → Bool) :
    PolyEq (schemeMarkedReference s eta axis x)
      (sumPolys ((words s.incidences.length).map fun bs => globalUnchecked s eta axis bs x)) := by
  intro w
  rw [markedReference_equiv_sum_selectedRows s n cap f h eta axis x w,observe_sumPolys,observe_sumPolys,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro bs _
  exact polyEq_trans (selectedRowsProduct_equiv_ungroupedProduct s n cap f h eta axis x _ (fun z hz => zip_left_mem _ _ z hz))
    (polyEq_symm (globalUnchecked_equiv_ungroupedProduct s n cap f h eta axis ha bs x)) w

#print axioms rowRemoteProduct_equiv_incidenceProduct
#print axioms selectedRowsProduct_equiv_ungroupedProduct
#print axioms markedReference_equiv_sum_globalUnchecked

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev markedReference_globalExpansion := @markedReference_equiv_sum_globalUnchecked
abbrev rowRemoteProduct_flat := @rowRemoteProduct_equiv_incidenceProduct
abbrev selectedRows_flat := @selectedRowsProduct_equiv_ungroupedProduct


end GIR.Counting.MarkedExpansion
