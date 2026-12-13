import GIR.SAT.OccurrenceMultiplicity
import GIR.SAT.OccurrenceNumbering

/-! Structural bounds for the actual occurrence reduction. All degrees count
literal positions, not distinct clauses or distinct signed literals. -/
namespace GIR.SAT.Occurrence

/-- Variable IDs in all literal positions, in row order. -/
def occurrenceIds (f : GIR.CNF.Formula) : List Nat := f.flatten.map Prod.fst

/-- A variable's degree counts all literal positions, with multiplicity. -/
def occurrenceDegree (f : GIR.CNF.Formula) (j : Nat) : Nat := (occurrenceIds f).count j

private theorem occurrenceIds_append (f g : GIR.CNF.Formula) :
    occurrenceIds (f ++ g) = occurrenceIds f ++ occurrenceIds g := by
  simp [occurrenceIds, List.flatten_append]

private theorem occurrenceIds_cons (r : List GIR.CNF.Literal) (f : GIR.CNF.Formula) :
    occurrenceIds (r :: f) = r.map Prod.fst ++ occurrenceIds f := by
  simp [occurrenceIds, List.flatten_cons]

/-- Membership in a row supplies a sublist of the full occurrence list. -/
private theorem rowIds_sublist (f : GIR.CNF.Formula) (r : List GIR.CNF.Literal) (hr : r ∈ f) :
    (r.map Prod.fst).Sublist (occurrenceIds f) := by
  induction f with
  | nil => simp at hr
  | cons a f ih =>
    rw [occurrenceIds_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.sublist_append_left _ _
    · exact (ih hr).trans (List.sublist_append_right _ _)

/-- Copy fibres have no repeated IDs, even if source variables repeat. -/
theorem copyGroup_nodup (orig : List Nat) (v : Nat) : (copyGroup orig v).Nodup := by
  have h := (List.filter_sublist (p := fun p : Nat × Nat => p.1 == v) (l := orig.zipIdx)).map Prod.snd
  apply List.Nodup.sublist h
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- Different source-variable fibres are disjoint. -/
theorem copyGroups_disjoint (orig : List Nat) {v w j : Nat} (hv : j ∈ copyGroup orig v)
    (hw : j ∈ copyGroup orig w) : v = w := by
  exact Option.some.inj (((mem_copyGroup orig v j).mp hv).symm.trans ((mem_copyGroup orig w j).mp hw))

private theorem groups_nodup (orig vs : List Nat) (hv : vs.Nodup) :
    (vs.flatMap (copyGroup orig)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun v _ => List.nodup_iff_pairwise_ne.mp (copyGroup_nodup orig v), ?_⟩
  apply (List.nodup_iff_pairwise_ne.mp hv).imp
  intro v w hne a ha b hb he
  subst b
  exact hne (copyGroups_disjoint orig ha hb)

private theorem groups_length_le (orig vs : List Nat) (hv : vs.Nodup) :
    (vs.flatMap (copyGroup orig)).length ≤ orig.length := by
  have hs : vs.flatMap (copyGroup orig) ⊆ List.range orig.length := by
    intro j hj
    obtain ⟨v, _, hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp ((mem_copyGroup orig v j).mp hj)
    exact List.mem_range.mpr h
  simpa using (groups_nodup orig vs hv).length_le_of_subset hs

private def pairClauses (ps : List (Nat × Nat)) : GIR.CNF.Formula :=
  ps.map fun (j,k) => [(j,false),(k,true)]

private theorem pairClauses_degree (ps : List (Nat × Nat)) (j : Nat) :
    occurrenceDegree (pairClauses ps) j = (ps.map Prod.fst).count j + (ps.map Prod.snd).count j := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    change occurrenceDegree ([(a,false),(b,true)] :: pairClauses ps) j = _
    unfold occurrenceDegree at ih ⊢
    rw [occurrenceIds_cons, List.count_append, ih]
    simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil]
    omega

private theorem pairClauses_size (ps : List (Nat × Nat)) :
    (occurrenceIds (pairClauses ps)).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    change (occurrenceIds ([(a,false),(b,true)] :: pairClauses ps)).length = _
    rw [occurrenceIds_cons, List.length_append, List.length_map, ih]
    simp; omega

/-- Each cycle contributes at most two incidences per occurrence in its input. -/
theorem cycle_degree_le (ids : List Nat) (j : Nat) :
    occurrenceDegree (cycle ids) j ≤ 2 * ids.count j := by
  cases ids with
  | nil => simp [cycle, occurrenceDegree, occurrenceIds]
  | cons a ids =>
    cases ids with
    | nil => simp [cycle, occurrenceDegree, occurrenceIds]
    | cons b rest =>
      change occurrenceDegree (pairClauses ((a :: b :: rest).zip (b :: rest ++ [a]))) j ≤ _
      rw [pairClauses_degree, List.map_fst_zip (by simp), List.map_snd_zip (by simp)]
      rw [List.count_append, List.count_cons]
      simp only [List.count_cons, List.count_nil]
      omega

/-- A cycle never contributes more clauses than its number of copy IDs. -/
theorem cycle_length_le (ids : List Nat) : (cycle ids).length ≤ ids.length := by
  cases ids with
  | nil => simp [cycle]
  | cons a ids => cases ids with
    | nil => simp [cycle]
    | cons b rest => simp [cycle, List.length_zip]

/-- A cycle contributes at most two literal positions per copy ID. -/
theorem cycle_occurrences_le (ids : List Nat) :
    (occurrenceIds (cycle ids)).length ≤ 2 * ids.length := by
  cases ids with
  | nil => simp [cycle, occurrenceIds]
  | cons a ids => cases ids with
    | nil => simp [cycle, occurrenceIds]
    | cons b rest =>
      change (occurrenceIds (pairClauses ((a :: b :: rest).zip (b :: rest ++ [a])))).length ≤ _
      rw [pairClauses_size, List.length_zip]
      omega

private theorem cycles_degree_le (orig vs : List Nat) (j : Nat) :
    occurrenceDegree (vs.flatMap fun v => cycle (copyGroup orig v)) j ≤
      2 * (vs.flatMap (copyGroup orig)).count j := by
  induction vs with
  | nil => simp [occurrenceDegree, occurrenceIds]
  | cons v vs ih =>
    simp only [List.flatMap_cons, occurrenceDegree, occurrenceIds_append, List.count_append] at ih ⊢
    have h := cycle_degree_le (copyGroup orig v) j
    unfold occurrenceDegree at h
    omega

private theorem cycles_length_le (orig vs : List Nat) :
    (vs.flatMap fun v => cycle (copyGroup orig v)).length ≤ (vs.flatMap (copyGroup orig)).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append]
    have h := cycle_length_le (copyGroup orig v)
    omega

private theorem cycles_occurrences_le (orig vs : List Nat) :
    (occurrenceIds (vs.flatMap fun v => cycle (copyGroup orig v))).length ≤
      2 * (vs.flatMap (copyGroup orig)).length := by
  induction vs with
  | nil => simp [occurrenceIds]
  | cons v vs ih =>
    simp only [List.flatMap_cons, occurrenceIds_append, List.length_append]
    have h := cycle_occurrences_le (copyGroup orig v)
    omega

/-- Every reduced variable occurs at most three times, even without validity
of the source. One original position and at most two cycle positions. -/
theorem reduce_degree_le (n : Nat) (f : GIR.CNF.Formula) (j : Nat) :
    occurrenceDegree (reduce n f).formula j ≤ 3 := by
  rw [reduce_formula_copyGroups, List.flatMap_map]
  unfold occurrenceDegree
  rw [occurrenceIds_append, List.count_append]
  have hsource : (occurrenceIds (numberRows f 0)).count j ≤ 1 := by
    rw [occurrenceIds, numberRows_indices, (List.nodup_range' (s := 0) (n := f.flatten.length)).count]
    split <;> omega
  have hgroups : ((List.range n).flatMap (copyGroup (reduce n f).originals)).count j ≤ 1 := by
    rw [(groups_nodup _ _ List.nodup_range).count]
    split <;> omega
  have hcycles := cycles_degree_le (reduce n f).originals (List.range n) j
  unfold occurrenceDegree at hcycles
  omega

private theorem numberedRows_length (f : GIR.CNF.Formula) (i : Nat) : (numberRows f i).length = f.length := by
  have h := congrArg List.length (numberRows_rowLengths f i)
  simpa only [List.length_map] using h

/-- Number of fresh variables equals the original occurrence count. -/
theorem reduce_variable_count (n : Nat) (f : GIR.CNF.Formula) : (reduce n f).n = f.flatten.length := by
  simp only [reduce, List.length_map]

/-- The number of added clauses is at most the number of source literals.
Empty source clauses are retained, so the bound includes the original rows. -/
theorem reduce_clause_count_le (n : Nat) (f : GIR.CNF.Formula) :
    (reduce n f).formula.length ≤ f.length + f.flatten.length := by
  rw [reduce_formula_copyGroups, List.flatMap_map, List.length_append, numberedRows_length]
  have h := cycles_length_le (reduce n f).originals (List.range n)
  have hg := groups_length_le (reduce n f).originals (List.range n) List.nodup_range
  have ho : (reduce n f).originals.length = f.flatten.length := by simp only [reduce, List.length_map]
  omega

/-- GIR.CNF.Literal-position overhead is at most a factor of three. -/
theorem reduce_literal_count_le (n : Nat) (f : GIR.CNF.Formula) :
    (reduce n f).formula.flatten.length ≤ 3 * f.flatten.length := by
  have hs : (occurrenceIds (numberRows f 0)).length = f.flatten.length := by
    rw [occurrenceIds, numberRows_indices, List.length_range']
  have hc := cycles_occurrences_le (reduce n f).originals (List.range n)
  have hg := groups_length_le (reduce n f).originals (List.range n) List.nodup_range
  have ho : (reduce n f).originals.length = f.flatten.length := by simp only [reduce, List.length_map]
  have he : (reduce n f).formula.flatten.length = (occurrenceIds (reduce n f).formula).length := by simp only [occurrenceIds, List.length_map]
  rw [he, reduce_formula_copyGroups, List.flatMap_map, occurrenceIds_append, List.length_append, hs]
  omega


private theorem cycle_row_shape (ids : List Nat) (r : List GIR.CNF.Literal) (hr : r ∈ cycle ids) :
    ∃ a b, a ∈ ids ∧ b ∈ ids ∧ r = [(a,false),(b,true)] := by
  cases ids with
  | nil => simp [cycle] at hr
  | cons a ids => cases ids with
    | nil => simp [cycle] at hr
    | cons b rest =>
      obtain ⟨⟨j,k⟩, h, rfl⟩ := List.mem_map.mp hr
      have h₁ := (List.of_mem_zip h).1
      have h₂ := (List.of_mem_zip h).2
      exact ⟨j,k,h₁,by simpa [List.mem_append, or_comm, or_left_comm, or_assoc] using h₂,rfl⟩

private theorem path_pairs_distinct (a z : Nat) (ids : List Nat)
    (hn : (a :: ids).Nodup) (hz : z ∉ a :: ids) :
    ∀ p ∈ (a :: ids).zip (ids ++ [z]), p.1 ≠ p.2 := by
  induction ids generalizing a with
  | nil =>
    intro p hp
    simp at hp
    subst p
    intro h
    change a = z at h
    exact hz (by simp [← h])
  | cons b rest ih =>
    intro p hp
    change p ∈ (a,b) :: ((b :: rest).zip (rest ++ [z])) at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro he
      change a = b at he
      exact (List.nodup_cons.mp hn).1 (by simp [he])
    · exact ih b (List.nodup_cons.mp hn).2 (fun h => hz (List.mem_cons_of_mem _ h)) p hp

/-- The wraparound edge does not introduce a repeated variable within a row. -/
theorem cycle_row_nodup (ids : List Nat) (hn : ids.Nodup) (r : List GIR.CNF.Literal)
    (hr : r ∈ cycle ids) : (r.map Prod.fst).Nodup := by
  cases ids with
  | nil => simp [cycle] at hr
  | cons a ids => cases ids with
    | nil => simp [cycle] at hr
    | cons b rest =>
      obtain ⟨⟨j,k⟩, h, rfl⟩ := List.mem_map.mp hr
      change (j,k) ∈ (a,b) :: ((b :: rest).zip (rest ++ [a])) at h
      have hd : j ≠ k := by
        rcases List.mem_cons.mp h with he | he
        · cases he
          intro h
          exact (List.nodup_cons.mp hn).1 (by simp [h])
        · exact path_pairs_distinct b a rest (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn).1 (j,k) he
      simpa using hd

/-- Numbering preserves each source row width. The added rows have width two. -/
theorem reduce_width_le (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    ∀ r ∈ (reduce n f).formula, r.length ≤ 3 := by
  intro r hr
  rw [reduce_formula_copyGroups, List.mem_append] at hr
  rcases hr with hr | hr
  · have h : r.length ∈ (numberRows f 0).map List.length := List.mem_map.mpr ⟨r,hr,rfl⟩
    rw [numberRows_rowLengths] at h
    obtain ⟨row,hm,he⟩ := List.mem_map.mp h
    have hv' := List.all_eq_true.mp hv row hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    simpa [← he] using hv'.1
  · obtain ⟨g,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨a,b,_,_,rfl⟩ := cycle_row_shape g r hr
    simp

/-- Every reduced row has pairwise distinct variable IDs, as required by
simple incidence graph admission. -/
theorem reduce_rows_nodup (n : Nat) (f : GIR.CNF.Formula) :
    ∀ r ∈ (reduce n f).formula, (r.map Prod.fst).Nodup := by
  intro r hr
  rw [reduce_formula_copyGroups, List.mem_append] at hr
  rcases hr with hr | hr
  · apply List.Nodup.sublist (rowIds_sublist _ _ hr)
    rw [occurrenceIds, numberRows_indices]
    exact List.nodup_range'
  · obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    exact cycle_row_nodup _ (copyGroup_nodup _ _) _ hr

/-- All reduced variable IDs are in the declared range. -/
theorem reduce_rows_in_range (n : Nat) (f : GIR.CNF.Formula) :
    ∀ r ∈ (reduce n f).formula, ∀ j ∈ r.map Prod.fst, j < (reduce n f).n := by
  intro r hr j hj
  rw [reduce_formula_copyGroups, List.mem_append] at hr
  rcases hr with hr | hr
  · have hm := (rowIds_sublist _ _ hr).subset hj
    rw [occurrenceIds, numberRows_indices, List.mem_range'_1] at hm
    rw [reduce_variable_count]
    omega
  · obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨a,b,ha,hb,rfl⟩ := cycle_row_shape _ _ hr
    have hm : j ∈ copyGroup (reduce n f).originals v := by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp ((mem_copyGroup _ _ _).mp hm)
    exact hi

/-- Complete structural contract, independent of any geographic construction. -/
theorem occurrence_structural_bounds (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (reduce n f).n = f.flatten.length ∧
    (reduce n f).formula.length ≤ f.length + f.flatten.length ∧
    (reduce n f).formula.flatten.length ≤ 3 * f.flatten.length ∧
    (∀ j, occurrenceDegree (reduce n f).formula j ≤ 3) ∧
    (∀ r ∈ (reduce n f).formula, r.length ≤ 3 ∧ (r.map Prod.fst).Nodup ∧
      ∀ j ∈ r.map Prod.fst, j < (reduce n f).n) := by
  exact ⟨reduce_variable_count n f, reduce_clause_count_le n f, reduce_literal_count_le n f,
    reduce_degree_le n f, fun r hr => ⟨reduce_width_le n f hv r hr,
      reduce_rows_nodup n f r hr, reduce_rows_in_range n f r hr⟩⟩

/-- Exact semantic and structural specification of the existing reduction. -/
theorem occurrence_reduction_correct (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (models n f).length = 2^(reduce n f).unused *
      (models (reduce n f).n (reduce n f).formula).length ∧
    (reduce n f).n = f.flatten.length ∧
    (reduce n f).formula.length ≤ f.length + f.flatten.length ∧
    (reduce n f).formula.flatten.length ≤ 3 * f.flatten.length ∧
    (∀ j, occurrenceDegree (reduce n f).formula j ≤ 3) ∧
    (∀ r ∈ (reduce n f).formula, r.length ≤ 3 ∧ (r.map Prod.fst).Nodup ∧
      ∀ j ∈ r.map Prod.fst, j < (reduce n f).n) := by
  exact ⟨models_length_eq_unusedFactor_mul_reducedLength n f hv, occurrence_structural_bounds n f hv⟩

#print axioms copyGroup_nodup
#print axioms copyGroups_disjoint
#print axioms cycle_degree_le
#print axioms cycle_length_le
#print axioms cycle_occurrences_le
#print axioms cycle_row_nodup
#print axioms reduce_degree_le
#print axioms reduce_variable_count
#print axioms reduce_clause_count_le
#print axioms reduce_literal_count_le
#print axioms reduce_width_le
#print axioms reduce_rows_nodup
#print axioms reduce_rows_in_range
#print axioms occurrence_structural_bounds
#print axioms occurrence_reduction_correct
end GIR.SAT.Occurrence
