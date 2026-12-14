import Lean

/-! Occurrence-preserving finite sums in a commutative additive monoid,
using Lean core's operation laws rather than an extra dependency. -/
namespace GIR.FiniteSums

/-- Partition by a covered, duplicate-free key domain, preserving all occurrences. -/
theorem groupByKey_perm_of_coverage [BEq κ] [LawfulBEq κ] (key : α → Option κ) (ks : List κ) (xs : List α)
    (hn : ks.Nodup) (hc : ∀ x ∈ xs, ∃ k ∈ ks, key x = some k) :
    (ks.flatMap fun k => xs.filter fun x => key x == some k).Perm xs := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => exact False.elim (by simpa using hc x (by simp))
  | cons k ks ih =>
    have hn' := List.nodup_cons.mp hn
    let rest := xs.filter fun x => !(key x == some k)
    have hrest : ∀ x ∈ rest, ∃ j ∈ ks, key x = some j := by
      intro x hx
      have hh := List.mem_filter.mp hx
      obtain ⟨j,hj,he⟩ := hc x hh.1
      rcases List.mem_cons.mp hj with rfl | hj
      · simp [he] at hh
      · exact ⟨j,hj,he⟩
    have he : (ks.flatMap fun j => xs.filter fun x => key x == some j) =
        ks.flatMap (fun j => rest.filter fun x => key x == some j) := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : key x = some j
      · simp [hx, show j ≠ k from fun h => hn'.1 (h ▸ hj)]
      · simp [hx]
    rw [List.flatMap_cons,he]
    exact ((ih rest hn'.2 hrest).append_left _).trans (List.filter_append_perm _ _)

/-- The same partition, followed by an arbitrary occurrence-wise map. -/
theorem groupedMap_perm [BEq κ] [LawfulBEq κ] (key : α → Option κ) (ks : List κ) (xs : List α)
    (f : α → γ) (hn : ks.Nodup)
    (hc : ∀ x ∈ xs, ∃ k ∈ ks, key x = some k) :
    ((ks.map fun k => (xs.filter fun x => key x == some k).map f).flatten).Perm
      (xs.map f) := by
  have he : (ks.map fun k => (xs.filter fun x => key x == some k).map f).flatten =
      (ks.flatMap fun k => xs.filter fun x => key x == some k).map f := by
    simp only [List.flatMap,List.map_flatten,List.map_map,Function.comp_def]
  rw [he]
  exact (groupByKey_perm_of_coverage key ks xs hn hc).map f

/-- A weight need only agree on the actual enumerated domain. -/
theorem sum_congr_on [Add β] [Zero β] (xs : List α) (f g : α → β)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

variable {β : Type} [Add β] [Zero β]
  [Std.Associative (fun x y : β => x + y)]
  [Std.Commutative (fun x y : β => x + y)]
  [Std.LawfulIdentity (fun x y : β => x + y) 0]

theorem sum_map_add (xs : List α) (f g : α → β) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Std.LawfulLeftIdentity.left_id]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

omit [Std.Associative (fun x y : β => x + y)] [Std.Commutative (fun x y : β => x + y)] in
theorem sum_map_zero (xs : List α) : (xs.map fun _ => (0 : β)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,Std.LawfulLeftIdentity.left_id]

omit [Std.Associative (fun x y : β => x + y)] [Std.Commutative (fun x y : β => x + y)] in
theorem sum_single [BEq κ] [LawfulBEq κ] (ks : List κ) (a : κ) (v : β)
    (hn : ks.Nodup) (hm : a ∈ ks) :
    (ks.map fun i => if a == i then v else 0).sum = v := by
  induction ks with
  | nil => simp at hm
  | cons i ks ih =>
    have hh := List.nodup_cons.mp hn
    by_cases h : a = i
    · subst i
      have he : (ks.map fun i => if a == i then v else 0) = ks.map (fun _ => (0 : β)) := by
        apply List.map_congr_left
        intro i hi
        have hne : a ≠ i := fun h => hh.1 (h ▸ hi)
        simp [hne]
      simp [he,sum_map_zero,Std.LawfulRightIdentity.right_id]
    · have hm' : a ∈ ks := by simpa [h] using hm
      simp [h,ih hh.2 hm',Std.LawfulLeftIdentity.left_id]

omit [Std.Associative (fun x y : β => x + y)] [Std.Commutative (fun x y : β => x + y)] in
/-- Eliminate a pair of finite enumerations with exactly one contributing
pair. The hypothesis is on the enumerated domains, not on decoded values. -/
theorem sum_pair_eq_single [DecidableEq α] [BEq α] [LawfulBEq α]
    [DecidableEq γ] [BEq γ] [LawfulBEq γ]
    (xs : List α) (ys : List γ) (a : α) (b : γ) (v : β)
    (f : α → γ → β) (hx : xs.Nodup) (hy : ys.Nodup)
    (ha : a ∈ xs) (hb : b ∈ ys)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y = if x = a ∧ y = b then v else 0) :
    (xs.map fun x => (ys.map (f x)).sum).sum = v := by
  have he : (xs.map fun x => (ys.map (f x)).sum) =
      xs.map (fun x => if x = a then v else 0) := by
    apply List.map_congr_left
    intro x hxm
    have hmap : ys.map (f x) =
        ys.map (fun y => if x = a ∧ y = b then v else 0) :=
      List.map_congr_left (h x hxm)
    rw [hmap]
    by_cases hh : x = a
    · simp only [hh, true_and, ite_true]
      simpa only [beq_iff_eq, eq_comm (a := b)] using sum_single ys b v hy hb
    · simp [hh, sum_map_zero]
  rw [he]
  simpa only [beq_iff_eq, eq_comm (a := a)] using sum_single xs a v hx ha

/-- Finite Fubini for occurrence-preserving sums. -/
theorem sum_swap (xs : List α) (ys : List γ) (f : α → γ → β) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; exact (sum_map_zero ys).symm
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_map_add]

theorem sum_swap_three (xs : List α) (ys : List γ) (zs : List δ)
    (f : α → γ → δ → β) :
    (xs.map fun x => (ys.map fun y => (zs.map fun z => f x y z).sum).sum).sum =
      (zs.map fun z => (xs.map fun x => (ys.map fun y => f x y z).sum).sum).sum := by
  calc
    _ = (xs.map fun x => (zs.map fun z => (ys.map fun y => f x y z).sum).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      exact sum_swap ys zs (f x)
    _ = _ := sum_swap xs zs (fun x z => (ys.map fun y => f x y z).sum)

/-- Partition by a duplicate-free key domain. Every occurrence retains its
    original weight, including repeated entries and negative weights. -/
theorem sum_partition [BEq κ] [LawfulBEq κ] (xs : List α) (ks : List κ) (key : α → Option κ)
    (f : α → β) (hn : ks.Nodup)
    (hm : ∀ x ∈ xs, ∃ k ∈ ks, key x = some k) :
    (ks.map fun j => ((xs.filter fun x => key x == some j).map f).sum).sum = (xs.map f).sum := by
  let groups := ks.map fun k => (xs.filter fun x => key x == some k).map f
  have hp : groups.flatten.Perm (xs.map f) := groupedMap_perm key ks xs f hn hm
  have hs (ys : List (List β)) : (ys.map List.sum).sum = ys.flatten.sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.sum_append,ih]
  have hmap : groups.map List.sum = ks.map (fun j => ((xs.filter fun x => key x == some j).map f).sum) := by
    simp only [groups,List.map_map,Function.comp_def]
  rw [← hmap,hs,List.sum_eq_foldl,List.sum_eq_foldl]
  exact hp.foldl_eq' (fun x _ y _ z => by ac_rfl) 0

omit [Std.Associative (fun x y : β => x + y)] [Std.Commutative (fun x y : β => x + y)] in
theorem sum_filter_map (xs : List α) (p : α → Bool) (f : α → β) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Std.LawfulLeftIdentity.left_id]

omit [Std.Associative (fun x y : β => x + y)] [Std.Commutative (fun x y : β => x + y)] in
/-- Removing zero-weight occurrences preserves a finite weighted sum. -/
theorem sum_filter_of_zero (xs : List α) (p : α → Bool) (f : α → β)
    (h : ∀ x ∈ xs, p x = false → f x = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  rw [sum_filter_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases hp : p x <;> simp [hp, h x hx]

/-- Transport signed or unsigned weights through a complete occurrence
permutation. No set conversion or cancellation assumption is needed. -/
theorem sum_reindex (xs : List α) (ys : List γ) (f : α → γ)
    (w : γ → β) (h : (xs.map f).Perm ys) :
    (xs.map fun x => w (f x)).sum = (ys.map w).sum := by
  have hp := h.map w
  simp only [List.map_map, Function.comp_def] at hp
  simp only [List.sum_eq_foldl]
  exact hp.foldl_eq' (fun x _ y _ z => by ac_rfl) 0

omit [Std.Commutative (fun x y : β => x + y)] in
/-- Integrate over a finite family of lists, retaining every occurrence. -/
theorem sum_map_flatMap (xs : List α) (f : α → List γ) (w : γ → β) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

#print axioms sum_congr_on
#print axioms sum_reindex
#print axioms sum_map_flatMap
#print axioms sum_pair_eq_single
#print axioms sum_filter_of_zero
#print axioms groupByKey_perm_of_coverage
#print axioms groupedMap_perm
#print axioms sum_filter_map
#print axioms sum_map_add
#print axioms sum_map_zero
#print axioms sum_single
#print axioms sum_swap
#print axioms sum_swap_three
#print axioms sum_partition
end GIR.FiniteSums
