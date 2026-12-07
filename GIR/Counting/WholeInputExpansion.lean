import GIR.Counting.ClusterFactorOrder

/-! Exact whole-input expansion over the actual incidence mask domain.
All expanded lists are mathematical specifications only. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval ClusterEnumeration

def rowSelectionPoly (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs : List (I × Bool)) : Poly :=
  selectedClause s.width (zs.map fun z => unsatisfiedBranches s eta axis z.1 x) (zs.map Prod.snd)

def selectedRowsProduct (s : Scheme I H) (eta : H) (axis : Nat)
    (x : Nat → Bool) (zs : List (I × Bool)) : Poly :=
  product s.width ((List.range s.predicates.length).map fun row =>
    rowSelectionPoly s eta axis x (zs.filter fun z => (s.edge z.1).1 == row))

theorem rowSelectionPoly_equiv_of_perm (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs ts : List (I × Bool)) (hp : zs.Perm ts) :
    PolyEq (rowSelectionPoly s eta axis x zs) (rowSelectionPoly s eta axis x ts) := by
  unfold rowSelectionPoly selectedClause
  dsimp only
  rw [chosenFactors_zip,chosenFactors_zip,any_map_snd,any_map_snd,hp.any_eq (f := Prod.snd)]
  have hh := fold_product_perm (hp.map (selectedBranch s eta axis x)) (scalar s.width 1)
  intro w
  cases ts.any Prod.snd <;> simp only [Bool.false_eq_true,ite_false,ite_true,observe_add,observe_neg,product,hh w]

theorem selectedRowsProduct_equiv_of_perm (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool)
    (zs ts : List (I × Bool)) (hp : zs.Perm ts) :
    PolyEq (selectedRowsProduct s eta axis x zs) (selectedRowsProduct s eta axis x ts) := by
  intro w
  unfold selectedRowsProduct product
  exact observe_product_map_congr w _ _ _ (fun row _ =>
    rowSelectionPoly_equiv_of_perm s eta axis x _ _ (hp.filter (fun z => (s.edge z.1).1 == row))) _

theorem schemeMarkedClause_equiv_sum_taggedSelections (s : Scheme I H) (eta : H) (axis row : Nat)
    (x : Nat → Bool) :
    PolyEq (schemeMarkedClause s eta axis row x)
      (sumPolys ((taggedMasks (rowIncidences s row)).map (rowSelectionPoly s eta axis x))) := by
  intro w
  have hh := schemeMarkedClause_equiv_sum_selectedClauses s eta axis row x w
  rw [observe_sumPolys,List.map_map,List.length_map] at hh
  rw [hh,taggedMasks_words,observe_sumPolys]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro bs hb
  have hl := (mem_words _ _).mp hb
  unfold rowSelectionPoly
  have he : ((rowIncidences s row).zip bs).map Prod.fst = rowIncidences s row :=
    List.map_fst_zip (by omega)
  have he' : ((rowIncidences s row).zip bs).map Prod.snd = bs :=
    List.map_snd_zip (by omega)
  have hbranches : (((rowIncidences s row).zip bs).map fun z =>
      unsatisfiedBranches s eta axis z.1 x) =
      (rowIncidences s row).map (fun i => unsatisfiedBranches s eta axis i x) := by
    calc
      _ = (((rowIncidences s row).zip bs).map Prod.fst).map
          (fun i => unsatisfiedBranches s eta axis i x) := by rw [List.map_map] <;> rfl
      _ = _ := congrArg (List.map (fun i => unsatisfiedBranches s eta axis i x)) he
  rw [hbranches,he']

private theorem zipWith_self_map (cs : List α) (g : α → β) (f : α → β → γ) :
    List.zipWith f cs (cs.map g) = cs.map (fun c => f c (g c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- The marked reference expands over every original incidence occurrence
with no duplication, including empty rows and duplicate incidence values. -/
theorem markedReference_equiv_sum_selectedRows (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (x : Nat → Bool) :
    PolyEq (schemeMarkedReference s eta axis x)
      (sumPolys ((words s.incidences.length).map fun bs =>
        selectedRowsProduct s eta axis x (s.incidences.zip bs))) := by
  let cs := List.range s.predicates.length
  let key := fun i : I => (s.edge i).1
  let dom := fun row => taggedMasks (rowIncidences s row)
  let g := rowSelectionPoly s eta axis x
  let ds := cs.map fun row => (dom row).map g
  let obs := fun (w : Exponent → Int) zs => observe w (selectedRowsProduct s eta axis x zs)
  intro w
  have hprod : observe w (schemeMarkedReference s eta axis x) =
      observe w ((ds.map sumPolys).foldl mul (scalar s.width 1)) := by
    unfold schemeMarkedReference product ds
    rw [List.map_map]
    exact observe_product_map_congr w cs _ _ (fun row _ => schemeMarkedClause_equiv_sum_taggedSelections s eta axis row x) _
  rw [hprod,observe_product_expansion]
  unfold ds
  rw [expandProducts_choices cs dom (fun _ => g),List.map_map,observe_sumPolys]
  have hmap : (choiceWords (cs.map dom)).map (fun bs =>
      observe w ((List.zipWith (fun _ => g) cs bs).foldl mul (scalar s.width 1))) =
      (choiceWords (cs.map dom)).map (fun bs => obs w bs.flatten) := by
    apply List.map_congr_left
    intro bs hb
    have hproj : cs.map (fun row => bs.flatten.filter fun z => key z.1 == row) = bs :=
      filter_flatten_bucketChoices_eq key cs s.incidences bs List.nodup_range hb
    have hz : List.zipWith (fun _ => g) cs bs =
        cs.map (fun row => g (bs.flatten.filter fun z => key z.1 == row)) := by
      calc
        _ = List.zipWith (fun _ => g) cs (cs.map (fun row => bs.flatten.filter fun z => key z.1 == row)) :=
          congrArg (List.zipWith (fun _ => g) cs) hproj.symm
        _ = _ := zipWith_self_map _ _ _
    rw [hz] <;> rfl
  simp only [Function.comp_def]
  rw [hmap]
  have htag : taggedMasks (cs.flatMap (rowIncidences s)) =
      (choiceWords (cs.map dom)).map List.flatten := by
    change taggedMasks (cs.map (rowIncidences s)).flatten = _
    rw [taggedMasks_flatten,List.map_map] <;> rfl
  have hsum : ((choiceWords (cs.map dom)).map (fun bs => obs w bs.flatten)).sum =
      selectionSum (cs.flatMap (rowIncidences s)) (obs w) := by
    unfold selectionSum
    rw [htag,List.map_map] <;> rfl
  rw [hsum]
  have hp : (cs.flatMap (rowIncidences s)).Perm s.incidences :=
    groupByKey_perm_of_coverage key cs s.incidences List.nodup_range (fun i hi =>
      List.mem_range.mpr (by rw [h.dimensions.2]; exact (h.endpoints i hi).1))
  rw [selectionSum_perm hp (obs w) (fun a b hp => selectedRowsProduct_equiv_of_perm s eta axis x a b hp w)]
  unfold selectionSum
  rw [taggedMasks_words]
  simp only [List.map_map,Function.comp_def] <;> rfl

#print axioms rowSelectionPoly_equiv_of_perm
#print axioms selectedRowsProduct_equiv_of_perm
#print axioms schemeMarkedClause_equiv_sum_taggedSelections
#print axioms markedReference_equiv_sum_selectedRows

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev markedReference_selectedRows := @markedReference_equiv_sum_selectedRows
abbrev rowSelection_expansion := @schemeMarkedClause_equiv_sum_taggedSelections
abbrev rowSelectionPoly_perm := @rowSelectionPoly_equiv_of_perm
abbrev selectedRowsProduct_perm := @selectedRowsProduct_equiv_of_perm


end GIR.Counting.MarkedExpansion
