import GIR.SAT.Sparsification.ListPriority
import OAI.Algorithms.SubexponentialSAT.ExecCNF
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointSparsify

/-! Proof-only bridge from the concrete PolyT lists to the finite-set
sparsification semantics. No reference computation is called by the executable. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open GIR.CNF
open OAI.Algorithms.SubexponentialSAT

private theorem contains_eq (x : Literal) (c : Clause) : c.contains x = ExecCNF.contains x c := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem subset_eq (a b : Clause) : subset a b = ExecCNF.subset a b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change (b.contains x && subset xs b) = (ExecCNF.contains x b && ExecCNF.subset xs b)
    rw [contains_eq, ih]

private theorem equivalent_eq (a b : Clause) : equivalent a b = ExecCNF.equivalent a b := by
  simp [equivalent, ExecCNF.equivalent, subset_eq]

private theorem strictSubset_eq (a b : Clause) : strictSubset a b = ExecCNF.strictSubset a b := by
  simp [strictSubset, ExecCNF.strictSubset, subset_eq]

private theorem dedup_literals_eq (c : Clause) : dedupLast (· == ·) c = ExecCNF.dedupLiterals c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    rw [dedupLast_cons, ExecCNF.dedupLiterals, ih]
    have he : xs.any (fun y => x == y) = ExecCNF.contains x xs := by
      apply Bool.eq_iff_iff.mpr
      rw [ExecCNF.contains_true, List.any_eq_true]
      constructor
      · rintro ⟨y, hy, he⟩
        exact (beq_iff_eq.mp he) ▸ hy
      · intro hx
        exact ⟨x, hx, beq_self_eq_true x⟩
    rw [he]

private theorem dedup_clauses_eq (f : Formula) : dedupLast equivalent f = ExecCNF.dedupClauses f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    rw [dedupLast_cons, ExecCNF.dedupClauses, ih]
    have he : equivalent c = ExecCNF.equivalent c := funext (equivalent_eq c)
    rw [he]

/-- Exact equality of the actual suffix-scan absorption and the reference
last-occurrence normalization, including clause order. -/
theorem absorb_reference (f : Formula) : absorb f = ExecCNF.absorb f := by
  simp only [absorb, ExecCNF.absorb, dedup_clauses_eq, strictSubset_eq]

/-- All literal and clause deduplication, tautology deletion and absorption
are the existing normalization operations, not merely count-equivalent. -/
theorem normalize_reference (f : Formula) : normalize f = ExecCNF.normalize opposite f := by
  have he : (dedupLast (· == ·) : Clause → Clause) = ExecCNF.dedupLiterals := funext dedup_literals_eq
  simp only [normalize, ExecCNF.normalize, ExecCNF.removeTautologies, ExecCNF.cleanLiterals,
    absorb_reference, he, tautology, ExecCNF.tautology, contains_eq]

/-- Duplicate-free finite-set representation of the normalized formula. -/
theorem normalize_distinct (f : Formula) : ((normalize f).map ExecCNF.clauseSet).Nodup := by
  rw [normalize_reference]
  exact ExecCNF.normalize_map_nodup _ _

theorem normalize_literals_distinct (f : Formula) : ∀ c ∈ normalize f, c.Nodup := by
  rw [normalize_reference]
  exact ExecCNF.normalize_literal_nodup _ _

/-- The selected list counts each width/core clause exactly once. -/
theorem selected_set (f : Formula) (w : Nat) (h : Clause)
    (hn : ∀ c ∈ f, c.Nodup) :
    ExecCNF.formulaSet (selected f w h) =
      (ExecCNF.formulaSet f).filter (fun c => c.card = w ∧ ExecCNF.clauseSet h ⊆ c) := by
  ext c
  simp only [ExecCNF.mem_formulaSet, Finset.mem_filter, selected, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, subset_eq, ExecCNF.subset_true]
  constructor
  · rintro ⟨d, ⟨hd, hw, hs⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, (List.toFinset_card_of_nodup (hn d hd)).trans hw, hs⟩
  · rintro ⟨⟨d, hd, rfl⟩, hw, hs⟩
    exact ⟨d, ⟨hd, (List.toFinset_card_of_nodup (hn d hd)).symm.trans hw, hs⟩, rfl⟩

theorem selected_length (f : Formula) (w : Nat) (h : Clause)
    (hn : ∀ c ∈ f, c.Nodup) (hd : (f.map ExecCNF.clauseSet).Nodup) :
    (selected f w h).length =
      ((ExecCNF.formulaSet f).filter (fun c => c.card = w ∧ ExecCNF.clauseSet h ⊆ c)).card := by
  rw [← selected_set f w h hn]
  have hh : ((selected f w h).map ExecCNF.clauseSet).Nodup :=
    (List.Sublist.map ExecCNF.clauseSet List.filter_sublist).nodup hd
  simpa only [ExecCNF.formulaSet, List.length_map] using (List.toFinset_card_of_nodup hh).symm

/-- The retained clauses are exactly the complement of the selected family. -/
theorem keep_set (f : Formula) (w : Nat) (h : Clause)
    (hn : ∀ c ∈ f, c.Nodup) :
    ExecCNF.formulaSet (f.filter fun c => !(c.length == w && subset h c)) =
      ExecCNF.formulaSet f \ ExecCNF.formulaSet (selected f w h) := by
  rw [selected_set f w h hn]
  ext c
  simp only [ExecCNF.mem_formulaSet, List.mem_filter, Finset.mem_sdiff, Finset.mem_filter,
    ExecCNF.not_true_iff, Bool.and_eq_true, beq_iff_eq, subset_eq, ExecCNF.subset_true]
  constructor
  · rintro ⟨d, ⟨hd, ht⟩, rfl⟩
    refine ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro ⟨_, hw, hs⟩
    exact ht ⟨(List.toFinset_card_of_nodup (hn d hd)).symm.trans hw, hs⟩
  · rintro ⟨⟨d, hd, rfl⟩, ht⟩
    refine ⟨d, ⟨hd, ?_⟩, rfl⟩
    rintro ⟨hw, hs⟩
    exact ht ⟨⟨d, hd, rfl⟩, (List.toFinset_card_of_nodup (hn d hd)).trans hw, hs⟩

/-- The concrete petal computation is finite-set difference. -/
theorem petal_set (f : Formula) (w : Nat) (h : Clause) :
    ExecCNF.formulaSet ((selected f w h).map fun c => c.filter fun x => !(h.contains x)) =
      (ExecCNF.formulaSet (selected f w h)).image (fun c => c \ ExecCNF.clauseSet h) := by
  have hh (c : Clause) : ExecCNF.clauseSet (c.filter fun x => !(h.contains x)) =
      ExecCNF.clauseSet c \ ExecCNF.clauseSet h := by
    ext x
    simp [List.mem_filter]
  ext c
  simp only [ExecCNF.mem_formulaSet, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨d, ⟨a, ha, rfl⟩, he⟩
    exact ⟨ExecCNF.clauseSet a, ⟨a, ha, rfl⟩, (hh a).symm.trans he⟩
  · rintro ⟨d, ⟨a, ha, rfl⟩, he⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (hh a).trans he⟩

/-- The units in the second child force precisely the negated core. -/
theorem negated_units_set (h : Clause) :
    ExecCNF.formulaSet (h.map fun l => [opposite l]) =
      (ExecCNF.clauseSet h).image (fun l => {opposite l}) := by
  ext c
  simp only [ExecCNF.mem_formulaSet, List.mem_map, Finset.mem_image, ExecCNF.mem_clauseSet]
  constructor
  · rintro ⟨d, ⟨l, hl, rfl⟩, he⟩
    exact ⟨l, hl, by simpa using he⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by simpa using he⟩

/-- Both raw child lists denote the corresponding absorbed finite-set child.
This statement does not choose an order for the reference clauses. -/
theorem split_sets (f : Formula) (w : Nat) (h : Clause)
    (hn : ∀ c ∈ f, c.Nodup) :
    let F := ExecCNF.formulaSet f
    let H := ExecCNF.clauseSet h
    let S := F.filter (fun c => c.card = w ∧ H ⊆ c)
    let A := insert H (F \ S)
    let B := ((F \ S) ∪ S.image (fun c => c \ H)) ∪ H.image (fun l => {opposite l})
    ExecCNF.formulaSet (split f w h).1 = A.filter (fun c => ¬ ∃ d ∈ A, d ⊂ c) ∧
    ExecCNF.formulaSet (split f w h).2 = B.filter (fun c => ¬ ∃ d ∈ B, d ⊂ c) := by
  dsimp only
  unfold split
  simp only [absorb_reference, ExecCNF.formulaSet_absorb, ExecCNF.formulaSet_cons,
    ExecCNF.formulaSet_append, keep_set f w h hn, petal_set, negated_units_set,
    selected_set f w h hn, and_self]

#print axioms split_sets

#print axioms keep_set
#print axioms petal_set
#print axioms negated_units_set

#print axioms absorb_reference
#print axioms normalize_reference
#print axioms normalize_distinct
#print axioms normalize_literals_distinct
#print axioms selected_set
#print axioms selected_length
end GIR.Complexity.PolyTSparsificationSyntax
