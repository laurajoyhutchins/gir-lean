import GIR.Counting.ZeroCap
import GIR.Algebra.Evaluation

/-! Scalar evaluation of the existing contraction, without polynomial allocation.
This is a refinement of the same cluster, advice and selection traversal. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

def schemeLinearValue (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) : Int :=
  (s.terms i).foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      t.coefficient + acc else acc)
    (if remote then 0 else s.adviceConstant eta i)

theorem schemeLinearValue_eq_atOne (s : Scheme I H) (eta : H)
    (axis : Nat) (remote : Bool) (i : I) (x : Nat → Bool) :
    schemeLinearValue s eta axis remote i x =
      atOne (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearValue schemeLinearPart
  dsimp only
  have go (ts : List LinearTerm) (p : Poly) :
      ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          t.coefficient + acc else acc) (atOne p) =
      atOne (ts.foldl (fun acc t =>
        if (t.degree[axis]! != 0) == remote && x t.varId then
          insertTerm t.degree t.coefficient acc else acc) p) := by
    induction ts generalizing p with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.foldl_cons]
      split <;> simp_all only [insert_atOne, ← ih]
  rw [← go,scalar_atOne]

private theorem atOne_neg (p : Poly) : atOne (neg p) = -atOne p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change -c + atOne (neg p) = -(c + atOne p)
    rw [ih]
    omega

def schemeClauseValue (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Int :=
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let factors := ins.map fun (i,b) =>
    if b then (if s.positive i then -1 else 1) else
      let l := schemeLinearValue s eta axis false i x
      if s.positive i then 1 + -l else l
  let v := -factors.prod
  if ins.any Prod.snd then v else 1 + v

theorem schemeClauseValue_eq_atOne (s : Scheme I H) (eta : H)
    (axis row : Nat) (selected : List (I × Bool)) (x : Nat → Bool) :
    schemeClauseValue s eta axis row selected x =
      atOne (schemeClausePart s eta axis row selected x) := by
  unfold schemeClauseValue schemeClausePart
  dsimp only
  simp only [schemeLinearValue_eq_atOne]
  split
  all_goals
    simp only [add_atOne,atOne_neg,scalar_atOne,product_atOne,List.map_map]
    congr 2
    apply List.map_congr_left
    intro z _
    rcases z with ⟨i,b⟩
    cases b <;> cases hp : s.positive i <;>
      simp [hp,Function.comp_def,scalar_atOne,add_atOne,atOne_neg]

def schemeClusterValue (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) : Int :=
  let vars := (List.range s.variables.length).filter fun j =>
    s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i =>
    s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    s.variables[(s.edge i).2]![axis]! == color
  (words vars.length).foldl (fun acc bits =>
    let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if s.localChecks eta gamma axis color assignment then
      let locals := rows.map fun i => schemeClauseValue s eta axis i selected assignment
      let rs := remotes.map fun (i,_) => schemeLinearValue s eta axis true i assignment
      acc + (locals ++ rs).prod
    else acc) 0

private theorem fold_atOne (ws : List α) (ok : α → Bool)
    (term : α → Poly) (acc : Poly) :
    ws.foldl (fun z w => if ok w then z + atOne (term w) else z) (atOne acc) =
      atOne (ws.foldl (fun p w => if ok w then add p (term w) else p) acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    cases h : ok w
    · simpa only [h,Bool.false_eq_true,if_false] using ih acc
    · simpa only [h,if_true,add_atOne] using ih (add acc (term w))

theorem schemeClusterValue_eq_atOne (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) :
    schemeClusterValue s eta gamma axis color selected =
      atOne (schemeClusterSum s eta gamma axis color selected) := by
  unfold schemeClusterValue schemeClusterSum
  dsimp only
  simp only [schemeClauseValue_eq_atOne,schemeLinearValue_eq_atOne]
  simpa only [atOne, List.map_nil,List.sum_nil] using
    (show (words ((List.range s.variables.length).filter fun j =>
        s.variables[j]![axis]! == color).length).foldl
        (fun acc bits =>
          let x := fun j => (((List.range s.variables.length).filter fun j =>
            s.variables[j]![axis]! == color).zip bits).any (fun (v,b) => v == j && b)
          if s.localChecks eta gamma axis color x then
            acc + atOne (product s.width
              (((List.range s.predicates.length).filter fun i =>
                s.predicates[i]![axis]! == color).map fun i =>
                  schemeClausePart s eta axis i selected x) ++
                ((selected.filter fun (i,b) => b &&
                  s.variables[(s.edge i).2]![axis]! == color).map fun (i,_) =>
                    schemeLinearPart s eta axis true i x)))
          else acc) (atOne []) = _ from
      fold_atOne _ _ _ [])

def schemeContractValue (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) : Int :=
  ((List.range s.colors).map fun color =>
    schemeClusterValue s eta gamma axis color (s.incidences.zip selection)).prod

theorem schemeContractValue_eq_atOne (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) :
    schemeContractValue s eta gamma axis selection =
      atOne (product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) := by
  simp only [schemeContractValue,product_atOne,List.map_map,Function.comp_def,
    schemeClusterValue_eq_atOne]

theorem schemeContractValue_eq_zeroCap (s : Scheme I H) (h : SchemeValid s n 0 f)
    (eta gamma : H) (m : Mask) (hm : m.length = s.incidences.length) :
    schemeContractValue s eta gamma 0 m = schemeContract s eta gamma 0 0 m := by
  rw [schemeContractValue_eq_atOne]
  have hd := schemeContractProduct_degreeBounds_of_valid s h eta gamma 0 m h.width_pos hm
  unfold schemeContract
  dsimp only
  have hf : (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma 0 color (s.incidences.zip m))).filter
        (fun (e,_) => owner 0 e == some 0) =
      product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma 0 color (s.incidences.zip m)) := by
    apply List.filter_eq_self.mpr
    intro t ht
    have hb := hd t ht
    simp [zero_degree_owner t.1 (by simpa [hb.1] using h.width_pos)
      (by simpa using hb.2.1)]
  rw [hf]
  rfl

/-- Scalar-only first-axis counter. Preserve the streamed advice traversal.
At cap zero there is exactly one selection, the all-false mask. -/
def countWithSchemeZeroCapScalar (s : Scheme I H) : Int :=
  foldChoices (fun etaFlat sum =>
    foldChoices (fun gammaFlat sum =>
      sum + schemeContractValue s (s.unpack etaFlat) (s.unpack gammaFlat) 0
        (List.replicate s.incidences.length false)) s.domains [] sum)
    s.domains [] 0

private theorem boundedMasks_zero (n : Nat) :
    boundedWeightMasks n 0 = [List.replicate n false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [boundedWeightMasks,ih,List.replicate_succ]

theorem countWithSchemeZeroCapScalar_eq (s : Scheme I H) (n : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n 0 f) :
    countWithSchemeZeroCapScalar s = countWithScheme s 0 := by
  rw [← countWithSchemeZeroCap_eq s n f h]
  unfold countWithSchemeZeroCapScalar countWithSchemeZeroCap
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] 0)
  funext etaFlat z
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] z)
  funext gammaFlat acc
  rw [foldMasks_eq_boundedWeightMasks_sum,boundedMasks_zero]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  rw [schemeContractValue_eq_zeroCap s h _ _ _ (by simp)]

#print axioms schemeLinearValue_eq_atOne
#print axioms schemeClauseValue_eq_atOne
#print axioms schemeClusterValue_eq_atOne
#print axioms schemeContractValue_eq_zeroCap
#print axioms countWithSchemeZeroCapScalar_eq

end GIR.Counting
