import GIR.Counting.AssignmentMultiplicity
import GIR.Counting.GenericExpansion

/-! Reindex the actual generic cluster contraction over global assignments.
Expanded lists are proof-only specifications. -/
namespace GIR.Counting
open GIR.RobustRetrieval ClusterEnumeration

/-- The actual cluster factor before summing its local assignments. -/
def checkedFactor (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  if s.localChecks eta gamma axis color x then
    let rows := (List.range s.predicates.length).filter fun i =>
      s.predicates[i]![axis]! == color
    let remotes := selected.filter fun (i,b) => b &&
      s.variables[(s.edge i).2]![axis]! == color
    product (s.width)
      (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
        remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x))
  else []

theorem schemeContributions_map (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) :
    schemeContributions s eta gamma axis color selected =
      (words (schemeClusterVars s axis color).length).map (fun bits =>
        checkedFactor s eta gamma axis color selected
          (readBits (schemeClusterVars s axis color) bits)) := rfl

private theorem zip_mem_left (xs : List α) (ys : List β) (z : α × β)
    (h : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at h
      rcases h with he | ht
      · rw [he]; simp
      · exact List.mem_cons_of_mem _ (ih ys ht)

/-- Locality follows from the bounded term indices, faithful markers,
two-local support and the check congruence of the abstract contract. -/
theorem checkedClusterFactor_eq_of_clusterAgree (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta gamma : H) (axis color : Nat)
    (ha : axis < s.width) (hc : color < s.colors)
    (selection : Mask) (x y : Nat → Bool) (hx : clusterAgree s axis color x y) :
    checkedFactor s eta gamma axis color (s.incidences.zip selection) x =
      checkedFactor s eta gamma axis color (s.incidences.zip selection) y := by
  let selected := s.incidences.zip selection
  have hi : ∀ z ∈ selected, z.1 ∈ s.incidences :=
    fun z hz => zip_mem_left _ _ z hz
  unfold checkedFactor
  rw [h.localCheckCongr eta gamma axis color x y ha hc hx]
  by_cases hc' : s.localChecks eta gamma axis color y
  · simp only [hc',ite_true]
    have hl : ((List.range s.predicates.length).filter
        fun i => s.predicates[i]![axis]! == color).map
          (fun i => schemeClausePart s eta axis i selected x) =
        ((List.range s.predicates.length).filter
        fun i => s.predicates[i]![axis]! == color).map
          (fun i => schemeClausePart s eta axis i selected y) := by
      apply List.map_congr_left
      intro row hr
      have he := beq_iff_eq.mp (List.mem_filter.mp hr).2
      apply schemeClausePart_congr
      intro z hz hrow
      apply schemeLinearPart_congr
      intro t ht hpart
      apply hx t.varId
      · rw [h.dimensions.1]
        exact h.termIndices z.1 (hi z hz) t ht
      · have hm := (h.markers z.1 (hi z hz) t ht).2 axis ha
        have hz0 : t.degree[axis]! = 0 := by simpa using hpart
        rw [hz0] at hm
        have hbeq : (s.predicates[(s.edge z.1).1]![axis]! ==
            s.variables[t.varId]![axis]!) = true := by
          split at hm
          · assumption
          · omega
        have hloc := beq_iff_eq.mp hbeq
        rw [← hloc,hrow,he]
    have hr : (selected.filter fun (i,b) => b &&
        s.variables[(s.edge i).2]![axis]! == color).map
          (fun (i,_) => schemeLinearPart s eta axis true i x) =
        (selected.filter fun (i,b) => b &&
        s.variables[(s.edge i).2]![axis]! == color).map
          (fun (i,_) => schemeLinearPart s eta axis true i y) := by
      apply List.map_congr_left
      rintro ⟨i,b⟩ hz
      have hh := List.mem_filter.mp hz
      have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh.2).2
      change schemeLinearPart s eta axis true i x = schemeLinearPart s eta axis true i y
      apply schemeLinearPart_congr
      intro t ht hpart
      have hinc := hi (i,b) hh.1
      apply hx t.varId
      · rw [h.dimensions.1]
        exact h.termIndices i hinc t ht
      · rcases h.twoLocal i hinc t ht axis ha with hlocal | hremote
        · have hm := (h.markers i hinc t ht).2 axis ha
          rw [hlocal] at hm
          simp only [BEq.rfl,ite_true] at hm
          rw [hm] at hpart
          contradiction
        · rw [hremote,he]
    change product s.width (_ ++ _) = product s.width (_ ++ _)
    rw [hl,hr]
  · simp [hc']

/-- Label the expanded products by the actual tuple of chosen words. -/
theorem expandProducts_choices (cs : List α) (dom : α → List β)
    (f : α → β → Poly) (acc : Poly) :
    expandProducts acc (cs.map fun c => (dom c).map (f c)) =
      (choiceWords (cs.map dom)).map
        (fun bs => (List.zipWith f cs bs).foldl mul acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,expandProducts,choiceWords,List.flatMap_map,List.map_flatMap]
    apply congrArg (fun g => (dom c).flatMap g)
    funext b
    rw [ih,List.map_map]
    rfl

def globalChecked (s : Scheme I H) (eta gamma : H) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) : Poly :=
  product (s.width) ((List.range s.colors).map fun color =>
    checkedFactor s eta gamma axis color (s.incidences.zip selection) x)

private theorem zipWith_range_map {α β : Type} [Inhabited α] (n : Nat)
    (bs : List α) (f : Nat → α → β) (hl : bs.length = n) :
    List.zipWith f (List.range n) bs = (List.range n).map (fun c => f c bs[c]!) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    have hidx : i < n := by simpa using hj
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range]
    rw [getElem!_pos bs i (by omega)]

/-- Reconstructing a global word preserves the local contribution exactly. -/
theorem clusterAssignmentProduct_eq_globalChecked (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (ha : axis < s.width)
    (selection : Mask) (bs : List Mask) (hb : bs ∈ assignmentChoices s axis) :
    (List.zipWith (fun color bits =>
      checkedFactor s eta gamma axis color (s.incidences.zip selection)
        (readBits (schemeClusterVars s axis color) bits))
      (List.range s.colors) bs).foldl mul (scalar (s.width) 1) =
      globalChecked s eta gamma axis selection (wordAssignment s (joinedWord s axis bs)) := by
  rw [zipWith_range_map _ _ _ (assignmentChoices_length s axis bs hb)]
  unfold globalChecked product
  have he : (List.range s.colors).map (fun color =>
      checkedFactor s eta gamma axis color (s.incidences.zip selection)
        (readBits (schemeClusterVars s axis color) bs[color]!)) =
      (List.range s.colors).map (fun color =>
        checkedFactor s eta gamma axis color (s.incidences.zip selection)
          (wordAssignment s (joinedWord s axis bs))) := by
    apply List.map_congr_left
    intro color hcolor
    apply checkedClusterFactor_eq_of_clusterAgree s n cap f h eta gamma axis color ha (List.mem_range.mp hcolor) selection
    intro j hj hc
    have hjoin : schemeJoinAssignment s axis (fun c => bs[c]!) j =
        readBits (schemeClusterVars s axis color) bs[color]! j := by
      unfold schemeJoinAssignment
      dsimp only
      rw [hc]
    have hw : wordAssignment s (joinedWord s axis bs) j =
        schemeJoinAssignment s axis (fun c => bs[c]!) j := by
      unfold wordAssignment joinedWord globalWord
      exact readBits_map _ _ _ (List.mem_range.mpr hj)
    exact hjoin.symm.trans hw.symm
  rw [he]

private theorem perm_int_sum (xs ys : List Int) (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h h' ih ih' => exact ih.trans ih'

/-- The actual contract equals the owned contribution summed over every
    global Boolean word, with all local checks still present. -/
theorem schemeContract_eq_globalAssignmentSum (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f)
    (eta gamma : H) (axis : Nat) (ha : axis < s.width) (selection : Mask) :
    schemeContract s eta gamma axis cap selection =
      ((words s.variables.length).map (fun w =>
        ownedSum cap axis (globalChecked s eta gamma axis selection
          (wordAssignment s w)))).sum := by
  rw [schemeContract_cartesian]
  have he : (List.range s.colors).map (fun color =>
      schemeContributions s eta gamma axis color (s.incidences.zip selection)) =
      (List.range s.colors).map (fun color =>
        (words (schemeClusterVars s axis color).length).map (fun bits =>
          checkedFactor s eta gamma axis color (s.incidences.zip selection)
            (readBits (schemeClusterVars s axis color) bits))) := by
    apply List.map_congr_left
    intro c _
    exact schemeContributions_map s eta gamma axis c (s.incidences.zip selection)
  rw [he,expandProducts_choices,List.map_map]
  have hh : (choiceWords ((List.range s.colors).map fun c =>
      words (schemeClusterVars s axis c).length)).map (fun bs =>
        ownedSum cap axis ((List.zipWith (fun color bits =>
          checkedFactor s eta gamma axis color (s.incidences.zip selection)
            (readBits (schemeClusterVars s axis color) bits))
          (List.range s.colors) bs).foldl mul (scalar (s.width) 1))) =
      (assignmentChoices s axis).map (fun bs =>
        ownedSum cap axis (globalChecked s eta gamma axis selection
          (wordAssignment s (joinedWord s axis bs)))) := by
    apply List.map_congr_left
    intro bs hb
    rw [clusterAssignmentProduct_eq_globalChecked s n cap f h eta gamma axis ha selection bs hb]
  simp only [Function.comp_def]
  rw [hh]
  have hp := (joinedAssignments_perm_variableWords s n cap f h axis ha).map (fun w =>
    ownedSum cap axis (globalChecked s eta gamma axis selection (wordAssignment s w)))
  simp only [List.map_map,Function.comp_def] at hp
  exact perm_int_sum _ _ hp

#print axioms schemeContributions_map
#print axioms checkedClusterFactor_eq_of_clusterAgree
#print axioms expandProducts_choices
#print axioms clusterAssignmentProduct_eq_globalChecked
#print axioms schemeContract_eq_globalAssignmentSum


/-- Ignore advice checks only in the mathematical specification. -/
def uncheckedFactor (s : Scheme I H) (eta : H) (axis color : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  let rows := (List.range s.predicates.length).filter fun i =>
    s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    s.variables[(s.edge i).2]![axis]! == color
  product (s.width)
    (rows.map (fun i => schemeClausePart s eta axis i selected x) ++
      remotes.map (fun (i,_) => schemeLinearPart s eta axis true i x))

def globalUnchecked (s : Scheme I H) (eta : H) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) : Poly :=
  product (s.width) ((List.range s.colors).map fun c =>
    uncheckedFactor s eta axis c (s.incidences.zip selection) x)

private theorem mul_nil_right (p : Poly) : mul p [] = [] := by
  unfold mul
  induction p with
  | nil => rfl
  | cons t ts ih =>
    exact ih

private theorem fold_mul_zero (ps : List Poly) : ps.foldl mul [] = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

private theorem checked_product (cs : List α) (test : α → Bool)
    (f : α → Poly) (acc : Poly) :
    (cs.map (fun c => if test c then f c else [])).foldl mul acc =
      if cs.all test then (cs.map f).foldl mul acc else [] := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.foldl_cons,List.all_cons]
    cases hc : test c
    · simp only [Bool.false_and,Bool.false_eq_true,ite_false]
      rw [mul_nil_right,fold_mul_zero]
    · simp only [Bool.true_and,ite_true]
      exact ih _

/-- A rejected cluster annihilates the whole global product; otherwise
    the factors are exactly the unchecked factors. -/
theorem globalChecked_eq_ite_checksAll (s : Scheme I H) (eta gamma : H) (axis : Nat)
    (selection : Mask) (x : Nat → Bool) :
    globalChecked s eta gamma axis selection x =
      if (List.range s.colors).all (fun color => s.localChecks eta gamma axis color x)
      then globalUnchecked s eta axis selection x else [] := by
  unfold globalChecked globalUnchecked product
  exact checked_product _ _ _ _

#print axioms globalChecked_eq_ite_checksAll

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev checkedFactor_congr := @checkedClusterFactor_eq_of_clusterAgree
abbrev tuple_product_global := @clusterAssignmentProduct_eq_globalChecked
abbrev schemeContract_global := @schemeContract_eq_globalAssignmentSum
abbrev globalChecked_gate := @globalChecked_eq_ite_checksAll


end GIR.Counting
