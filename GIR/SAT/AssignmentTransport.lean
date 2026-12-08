import GIR.SAT.Reduction

/-! Copy fibres and assignment transport for the occurrence reduction. -/
namespace GIR.Reduction
open GIR.Counting

/-- The copy group used by `reduce` for one original variable. -/
def copyGroup (orig : List Nat) (v : Nat) : List Nat :=
  (orig.zipIdx.filter (fun p => p.1 == v)).map Prod.snd

/-- A copy belongs to exactly the fibre of its original variable. -/
theorem mem_copyGroup (orig : List Nat) (v j : Nat) :
    j ∈ copyGroup orig v ↔ orig[j]? = some v := by
  simp only [copyGroup, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,k⟩, ⟨h, ha⟩, hk⟩
    change a = v at ha
    change k = j at hk
    subst a
    subst k
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zipIdx] at he
    have hji : j = i := by simpa using congrArg Prod.snd he.symm
    subst j
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simpa using hi, congrArg Prod.fst he⟩
  · intro h
    obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨(v,j), ⟨?_, rfl⟩, rfl⟩
    apply List.mem_iff_getElem.mpr
    exact ⟨j, by simpa using hj, by simp [List.getElem_zipIdx, hv]⟩

/-- The equality clauses appended by the actual executable reduction. -/
theorem reduce_formula_copyGroups (n : Nat) (f : GIR.CNF.Formula) :
    (reduce n f).formula = numberRows f 0 ++
      ((List.range n).map (copyGroup (reduce n f).originals)).flatMap cycle := rfl

/-- Formula evaluation in the literal semantics used by the counter. -/
def satisfies (x : Nat → Bool) (f : GIR.CNF.Formula) : Bool :=
  f.all fun row => row.any fun l => x l.1 == l.2

/-- Lift an original assignment to every copy position. Values outside the
    finite occurrence list are immaterial. -/
def liftAssignment (orig : List Nat) (x : Nat → Bool) (j : Nat) : Bool :=
  x (orig[j]?.getD 0)

/-- Numbering preserves satisfaction whenever each numbered literal reads
    the same value as its source occurrence. -/
theorem numberRows_satisfies (f : GIR.CNF.Formula) (i : Nat) (x y : Nat → Bool)
    (h : ∀ l j, (l,j) ∈ f.flatten.zipIdx i → y j = x l.1) :
    satisfies y (numberRows f i) = satisfies x f := by
  induction f generalizing i with
  | nil => rfl
  | cons row rest ih =>
    have hrow : ∀ l j, (l,j) ∈ row.zipIdx i → y j = x l.1 := by
      intro l j hj
      apply h l j
      simp only [List.flatten_cons, List.zipIdx_append]
      exact List.mem_append_left _ hj
    have hrest : ∀ l j, (l,j) ∈ rest.flatten.zipIdx (i+row.length) → y j = x l.1 := by
      intro l j hj
      apply h l j
      simp only [List.flatten_cons, List.zipIdx_append]
      exact List.mem_append_right _ hj
    simp only [numberRows, satisfies, List.all_cons]
    rw [show (numberRows rest (i+row.length)).all (fun row => row.any fun l => y l.1 == l.2) =
      rest.all (fun row => row.any fun l => x l.1 == l.2) from ih _ hrest]
    have hr : ((row.zipIdx.map fun (l,j) => (i+j,l.2)).any fun l => y l.1 == l.2) =
        row.any (fun l => x l.1 == l.2) := by
      rw [List.any_map]
      have hh : ∀ p ∈ row.zipIdx, (y (i+p.2) == p.1.2) = (x p.1.1 == p.1.2) := by
        intro ⟨l,j⟩ hp
        obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zipIdx] at he
        have hj : j = k := by simpa using congrArg Prod.snd he.symm
        have hl : row[k]'(by simpa using hk) = l := congrArg Prod.fst he
        have hm : (l,i+j) ∈ row.zipIdx i := by
          apply List.mem_iff_getElem.mpr
          exact ⟨k, by simpa using hk, by simp [List.getElem_zipIdx, hl, hj]⟩
        simp [hrow l (i+j) hm]
      have hmap : (row.zipIdx.any (fun p => y (i+p.2) == p.1.2)) =
          row.zipIdx.any (fun p => x p.1.1 == p.1.2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨p,hp,htrue⟩
          exact ⟨p,hp, (hh p hp).symm.trans htrue⟩
        · rintro ⟨p,hp,htrue⟩
          exact ⟨p,hp, (hh p hp).trans htrue⟩
      change (row.zipIdx.any (fun p => y (i+p.2) == p.1.2)) = _
      rw [hmap]
      calc
        row.zipIdx.any (fun p => x p.1.1 == p.1.2) =
            (row.zipIdx.map Prod.fst).any (fun l => x l.1 == l.2) := by rw [List.any_map]; rfl
        _ = _ := by rw [List.zipIdx_map_fst]
    rw [hr]

/-- The canonical lift preserves the actual numbered source clauses. -/
theorem lift_satisfies_numberRows (n : Nat) (f : GIR.CNF.Formula) (x : Nat → Bool) :
    satisfies (liftAssignment (reduce n f).originals x) (numberRows f 0) = satisfies x f := by
  apply numberRows_satisfies
  intro l j h
  obtain ⟨_, hj, hl⟩ := List.mem_zipIdx h
  simp only [Nat.zero_add, Nat.sub_zero] at hj hl
  change x (((f.flatten.map Prod.fst)[j]?).getD 0) = x l.1
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, hl]
  rfl

/-- Project a copy assignment by taking the first occurrence of each original
    variable. Unused variables are set false, not treated as uniquely fixed. -/
def projectAssignment (orig : List Nat) (y : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ orig then y (orig.findIdx (· == v)) else false

/-- For a used variable the chosen representative really is one of its copies. -/
theorem representative_mem_copyGroup (orig : List Nat) (v : Nat) (hv : v ∈ orig) :
    orig.findIdx (· == v) ∈ copyGroup orig v := by
  apply (mem_copyGroup orig v _).mpr
  have h : orig.findIdx (· == v) < orig.length := List.findIdx_lt_length.mpr ⟨v, hv, by simp⟩
  have he : orig[orig.findIdx (· == v)] = v := by
    exact beq_iff_eq.mp (List.findIdx_getElem (w := h))
  rw [List.getElem?_eq_getElem h, he]

/-- Lifting and projecting recovers the source assignment on used variables. -/
theorem project_lift_used (orig : List Nat) (x : Nat → Bool) (v : Nat) (hv : v ∈ orig) :
    projectAssignment orig (liftAssignment orig x) v = x v := by
  have h := (mem_copyGroup orig v _).mp (representative_mem_copyGroup orig v hv)
  unfold projectAssignment
  simp only [hv, ite_true]
  unfold liftAssignment
  rw [h]
  rfl

/-- A copy assignment constant on each fibre is recovered exactly at every
    actual copy position by projection followed by lifting. -/
theorem lift_project_copy (orig : List Nat) (y : Nat → Bool)
    (hc : ∀ v a b, a ∈ copyGroup orig v → b ∈ copyGroup orig v → y a = y b)
    (j : Nat) (hj : j < orig.length) :
    liftAssignment orig (projectAssignment orig y) j = y j := by
  let v := orig[j]
  have hv : v ∈ orig := List.getElem_mem hj
  have hmem : j ∈ copyGroup orig v := (mem_copyGroup orig v j).mpr (List.getElem?_eq_getElem hj)
  have hrep := representative_mem_copyGroup orig v hv
  have he := hc v (orig.findIdx (· == v)) j hrep hmem
  unfold liftAssignment
  rw [List.getElem?_eq_getElem hj]
  change projectAssignment orig y v = y j
  simp [projectAssignment, hv, he]

/-- Projecting a fibre-constant assignment preserves satisfaction of source
    clauses, including empty clauses and repeated literal occurrences. -/
theorem project_satisfies_numberRows (n : Nat) (f : GIR.CNF.Formula) (y : Nat → Bool)
    (hc : ∀ v a b, a ∈ copyGroup (reduce n f).originals v →
      b ∈ copyGroup (reduce n f).originals v → y a = y b) :
    satisfies y (numberRows f 0) =
      satisfies (projectAssignment (reduce n f).originals y) f := by
  apply numberRows_satisfies
  intro l j h
  obtain ⟨_, hj, hl⟩ := List.mem_zipIdx h
  simp only [Nat.zero_add, Nat.sub_zero] at hj hl
  have hj' : j < (reduce n f).originals.length := by
    change j < (f.flatten.map Prod.fst).length
    simpa only [List.length_map] using hj
  have hval : (reduce n f).originals[j]? = some l.1 := by
    change (f.flatten.map Prod.fst)[j]? = some l.1
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, hl]
    rfl
  have he := lift_project_copy (reduce n f).originals y hc j hj'
  simpa [liftAssignment, hval] using he.symm

/-- The actual reduced formula checks exactly its numbered rows and the
    equality of all copies of each declared original variable. -/
theorem reduce_satisfied_iff (n : Nat) (f : GIR.CNF.Formula) (y : Nat → Bool) :
    satisfies y (reduce n f).formula = true ↔
      satisfies y (numberRows f 0) = true ∧
      ∀ v, v < n → ∀ a b, a ∈ copyGroup (reduce n f).originals v →
        b ∈ copyGroup (reduce n f).originals v → y a = y b := by
  rw [reduce_formula_copyGroups]
  simp only [satisfies, List.all_append, Bool.and_eq_true, List.all_flatMap,
    List.all_map, Function.comp_def, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hrows, hcycles⟩
    constructor
    · exact hrows
    · intro v hv a b ha hb
      have he := (cycle_satisfied_iff y (copyGroup (reduce n f).originals v)).mp
        (List.all_eq_true.mpr (hcycles v hv))
      exact he a ha b hb
  · rintro ⟨hrows, hcopies⟩
    constructor
    · exact hrows
    · intro v hv row hr
      have he := (cycle_satisfied_iff y (copyGroup (reduce n f).originals v)).mpr
        (fun a ha b hb => hcopies v hv a b ha hb)
      exact List.all_eq_true.mp he row hr

/-- Lifting satisfies every cycle by construction and preserves the exact
    Boolean satisfaction value of the whole reduced CNF. -/
theorem lift_satisfies_reduce (n : Nat) (f : GIR.CNF.Formula) (x : Nat → Bool) :
    satisfies (liftAssignment (reduce n f).originals x) (reduce n f).formula = satisfies x f := by
  apply Bool.eq_iff_iff.mpr
  rw [reduce_satisfied_iff, lift_satisfies_numberRows]
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, ?_⟩
    intro v _ a b ha hb
    have ha' := (mem_copyGroup (reduce n f).originals v a).mp ha
    have hb' := (mem_copyGroup (reduce n f).originals v b).mp hb
    unfold liftAssignment
    rw [ha', hb']

/-- Valid source identifiers ensure every nonempty copy fibre is constrained
    by a cycle in the reduction. -/
theorem validInput_originals_lt (n : Nat) (f : GIR.CNF.Formula) (h : validInput n f = true) :
    ∀ v ∈ (reduce n f).originals, v < n := by
  intro v hv
  change v ∈ f.flatten.map Prod.fst at hv
  obtain ⟨l, hl, he⟩ := List.mem_map.mp hv
  obtain ⟨row, hr, hlr⟩ := List.mem_flatten.mp hl
  have hh := List.all_eq_true.mp h row hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hb := List.all_eq_true.mp hh.2 l hlr
  simpa [he] using hb

/-- Every satisfying reduced assignment projects to a satisfying original
    assignment, and projection followed by lifting recovers every copy. -/
theorem project_satisfying_reduce (n : Nat) (f : GIR.CNF.Formula) (y : Nat → Bool)
    (hv : validInput n f = true) (hy : satisfies y (reduce n f).formula = true) :
    satisfies (projectAssignment (reduce n f).originals y) f = true ∧
      ∀ j, j < (reduce n f).n →
        liftAssignment (reduce n f).originals (projectAssignment (reduce n f).originals y) j = y j := by
  obtain ⟨hrows, hcycles⟩ := (reduce_satisfied_iff n f y).mp hy
  have hc : ∀ v a b, a ∈ copyGroup (reduce n f).originals v →
      b ∈ copyGroup (reduce n f).originals v → y a = y b := by
    intro v a b ha hb
    have ha' := (mem_copyGroup (reduce n f).originals v a).mp ha
    have hm : v ∈ (reduce n f).originals := List.mem_iff_getElem?.mpr ⟨a, ha'⟩
    exact hcycles v (validInput_originals_lt n f hv v hm) a b ha hb
  constructor
  · rw [← project_satisfies_numberRows n f y hc]
    exact hrows
  · intro j hj
    apply lift_project_copy _ _ hc j
    change j < (f.flatten.map Prod.fst).length at hj
    exact hj

#print axioms mem_copyGroup
#print axioms reduce_formula_copyGroups
#print axioms numberRows_satisfies
#print axioms lift_satisfies_numberRows
#print axioms representative_mem_copyGroup
#print axioms project_lift_used
#print axioms lift_project_copy
#print axioms project_satisfies_numberRows
#print axioms reduce_satisfied_iff
#print axioms lift_satisfies_reduce
#print axioms validInput_originals_lt
#print axioms project_satisfying_reduce
end GIR.Reduction
