import Lean

/-! Ordered finite enumeration and generic proof-side fold witnesses. -/
namespace GIR
@[simp] def cartesianWords : List (List α) → List (List α)
  | [] => [[]]
  | dom::ds => dom.flatMap fun v => (cartesianWords ds).map (v :: ·)

theorem cartesianWords_length (ds : List (List α)) (w : List α)
    (h : w ∈ cartesianWords ds) : w.length = ds.length := by
  induction ds generalizing w with
  | nil => simp_all
  | cons dom ds ih =>
    obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    simp [ih t ht]

theorem cartesianWords_nodup (ds : List (List α))
    (h : ∀ d ∈ ds, d.Nodup) : (cartesianWords ds).Nodup := by
  induction ds with
  | nil => simp
  | cons dom ds ih =>
    have ht := ih (fun d hd => h d (by simp [hd]))
    have aux (xs : List α) (hn : xs.Nodup) :
        (xs.flatMap fun v => (cartesianWords ds).map (v :: ·)).Nodup := by
      induction xs with
      | nil => simp
      | cons v xs ihx =>
        rw [List.flatMap_cons,List.nodup_append]
        have hh := List.nodup_cons.mp hn
        refine ⟨List.Pairwise.map (v :: ·) (fun a b hab he => hab (List.cons.inj he).2) ht,ihx hh.2,?_⟩
        intro a ha b hb he
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hb
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
        exact hh.1 ((List.cons.inj he).1.symm ▸ hu)
    exact aux dom (h dom (by simp))

/-- A left inverse on the enumerated domain preserves distinct occurrences. -/
theorem map_nodup_of_leftInverseOn (xs : List α) (f : α → β) (g : β → α)
    (hn : xs.Nodup) (h : ∀ x ∈ xs, g (f x) = x) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
  intro a b ha hb hab he
  exact hab ((h a ha).symm.trans ((congrArg g he).trans (h b hb)))

/-- A right inverse on the target domain establishes complete enumeration. -/
theorem mem_map_iff_of_rightInverseOn (xs : List α) (ys : List β)
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ xs, f x ∈ ys) (hg : ∀ y ∈ ys, g y ∈ xs)
    (h : ∀ y ∈ ys, f (g y) = y) (y : β) : y ∈ xs.map f ↔ y ∈ ys := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hf x hx
  · intro hy
    exact List.mem_map.mpr ⟨g y, hg y hy, h y hy⟩

#print axioms map_nodup_of_leftInverseOn
#print axioms mem_map_iff_of_rightInverseOn

theorem foldl_option (p : α → Option β) (f : γ → β → γ)
    (xs : List α) (z : γ) :
    xs.foldl (fun a c => (p c).elim a (f a)) z = (xs.filterMap p).foldl f z := by
  rw [List.foldl_filterMap]
  congr 1
  funext a c
  cases p c <;> rfl

theorem foldl_collect (xs : List α) (a : List α) :
    xs.foldl (fun a b => a++[b]) a = a++xs := by
  rw [List.foldl_append_eq_append]
  change a ++ xs.flatMap (fun x => [x]) = a ++ xs
  rw [List.flatMap_singleton']

theorem foldl_option_sum (p : α → Option β) (f : β → Int)
    (xs : List α) (z : Int) :
    xs.foldl (fun a c => a+(p c).elim 0 f) z = (xs.filterMap p).foldl (fun a d => a+f d) z := by
  rw [← foldl_option]
  congr 1
  funext a c
  cases p c <;> simp

theorem finiteBound (f : α → Nat) (xs : List α) : ∃ B, ∀ x ∈ xs, f x ≤ B :=
  ⟨(xs.map f).max?.getD 0, fun x hx => List.le_max?_getD_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩

theorem prefixBound (f : β → α → β) (cost : β → Nat) (xs : List α) (z : β) :
    ∃ B, ∀ l, l <+: xs → cost (l.foldl f z) ≤ B := by
  obtain ⟨B,hB⟩ := finiteBound (fun n => cost ((xs.take n).foldl f z)) (List.range (xs.length+1))
  refine ⟨B,?_⟩
  intro l hl
  have h := hB l.length (List.mem_range.mpr (by have := hl.sublist.length_le; omega))
  rw [← List.prefix_iff_eq_take.mp hl] at h
  exact h

theorem foldl_collect_option (p : α → Option β) (xs : List α) (a : List β) :
    xs.foldl (fun a c => (p c).elim a (fun b => a++[b])) a = a++xs.filterMap p := by
  rw [foldl_option,foldl_collect]

end GIR
