import GIR.Algebra.DegreeSupport
import GIR.Algebra.Evaluation

/-! Exact partition of a signed sparse polynomial by its executable owner.
The result counts list occurrences, including repeated keys and negative coefficients. -/
namespace GIR.Counting

private theorem partition_sum_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem partition_sum_zero (xs : List α) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem partition_sum_single (ks : List Nat) (a : Nat) (v : Int)
    (hn : ks.Nodup) (hm : a ∈ ks) :
    (ks.map fun i => if a = i then v else 0).sum = v := by
  induction ks with
  | nil => simp at hm
  | cons i ks ih =>
    have hh := List.nodup_cons.mp hn
    by_cases h : a = i
    · subst i
      have he : (ks.map fun i => if a = i then v else 0) = ks.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro i hi
        have hne : a ≠ i := fun h => hh.1 (h ▸ hi)
        simp [hne]
      simp [he,partition_sum_zero]
    · have hm' : a ∈ ks := by simpa [h] using hm
      simp [h,ih hh.2 hm']

/-- A stored occurrence cannot appear in two distinct owner filters. -/
theorem owner_filters_disjoint (cap i j : Nat) (p : Poly) (hij : i ≠ j) :
    ∀ t ∈ p.filter (fun (e,_) => owner cap e == some i),
      t ∉ p.filter (fun (e,_) => owner cap e == some j) := by
  intro t hi hj
  have he : owner cap t.1 = some i := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have hf : owner cap t.1 = some j := beq_iff_eq.mp (List.mem_filter.mp hj).2
  exact hij (Option.some.inj (he.symm.trans hf))

/-- Every integer-weighted observation partitions exactly, with no
normalization or cancellation assumptions. The weights may depend on the
whole stored occurrence. -/
theorem owner_filter_weighted_sum (cap u : Nat) (p : Poly) (f : Exponent × Int → Int)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map f).sum).sum = (p.map f).sum := by
  induction p with
  | nil => simpa using partition_sum_zero (List.range u)
  | cons t p ih =>
    obtain ⟨a,ha,hu⟩ := h t (by simp)
    have hr := ih (fun v hv => h v (by simp [hv]))
    have he : ((List.range u).map fun i => (((t::p).filter (fun (e,_) => owner cap e == some i)).map f).sum) =
        (List.range u).map (fun i => (if a = i then f t else 0) + ((p.filter (fun (e,_) => owner cap e == some i)).map f).sum) := by
      apply List.map_congr_left
      intro i _
      rcases t with ⟨e,c⟩
      by_cases h : a = i <;> simp [ha,h]
    rw [he,partition_sum_add,partition_sum_single _ a (f t) List.nodup_range (List.mem_range.mpr hu),hr]
    rfl

/-- Exact signed recovery at all-ones evaluation. -/
theorem owner_filter_sum (cap u : Nat) (p : Poly)
    (h : ∀ t ∈ p, ∃ a, owner cap t.1 = some a ∧ a < u) :
    ((List.range u).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  owner_filter_weighted_sum cap u p Prod.snd h

/-- The admitted degree bound is enough for exhaustive ownership. -/
theorem degreeWindow_owner_filter_sum {w a cap lo : Nat} {p : Poly}
    (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w) :
    ((List.range w).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  owner_filter_sum cap w p (fun t ht => by
    obtain ⟨i,hi,hil,_⟩ := degreeWindow_owner_exists hp hw t ht
    exact ⟨i,hi,hil⟩)

#print axioms owner_filters_disjoint
#print axioms owner_filter_weighted_sum
#print axioms owner_filter_sum
#print axioms degreeWindow_owner_filter_sum
end GIR.Counting
