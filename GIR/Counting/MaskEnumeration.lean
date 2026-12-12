import GIR.Counting.SchemeCounter

open GIR.Algebra

/-! Exact traversal of low-weight selections. The enumeration below is a
proof specification, not runtime storage. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def boundedWeightMasks : Nat → Nat → List Mask
  | 0,_ => [[]]
  | n+1,cap => (boundedWeightMasks n cap).map (false :: ·) ++
      if cap == 0 then [] else (boundedWeightMasks n (cap-1)).map (true :: ·)

theorem foldMasks_eq_boundedWeightMasks_foldl (f : Mask → β → β) (n cap : Nat) (acc : Mask) (z : β) :
    foldMasks f n cap acc z =
      (boundedWeightMasks n cap).foldl (fun a w => f (acc.reverse ++ w) a) z := by
  induction n generalizing cap acc z with
  | zero => simp [foldMasks,boundedWeightMasks]
  | succ n ih =>
    by_cases hc : cap = 0
    · subst cap
      simp [foldMasks,boundedWeightMasks,ih,List.foldl_map,List.reverse_cons,List.append_assoc]
    · simp [foldMasks,boundedWeightMasks,hc,ih,List.foldl_map,List.reverse_cons,List.append_assoc]

theorem boundedWeightMasks_mem_iff (n cap : Nat) (w : Mask) :
    w ∈ boundedWeightMasks n cap ↔ w.length = n ∧ weight w ≤ cap := by
  induction n generalizing cap w with
  | zero => cases w <;> simp [boundedWeightMasks,weight]
  | succ n ih =>
    cases w with
    | nil => simp [boundedWeightMasks]
    | cons b w =>
      cases b <;> by_cases hc : cap = 0 <;>
        simp [boundedWeightMasks,hc,ih,weight] <;> omega

theorem boundedWeightMasks_nodup (n cap : Nat) : (boundedWeightMasks n cap).Nodup := by
  induction n generalizing cap with
  | zero => simp [boundedWeightMasks]
  | succ n ih =>
    have hm (b : Bool) (c : Nat) : ((boundedWeightMasks n c).map (b :: ·)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp (ih c)).imp
        (fun h he => h (List.cons.inj he).2)
    by_cases hc : cap = 0
    · simpa [boundedWeightMasks,hc] using hm false cap
    · simp only [boundedWeightMasks,hc,beq_iff_eq,ite_false]
      apply List.nodup_append.mpr
      refine ⟨hm false cap,hm true (cap-1),?_⟩
      intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (List.cons.inj he).1

private theorem countP_single_of_nodup (xs : List Mask) (w : Mask)
    (hn : xs.Nodup) (hm : w ∈ xs) : xs.countP (fun v => v == w) = 1 := by
  induction xs with
  | nil => simp at hm
  | cons v xs ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases he : v = w
    · subst v
      have hz : xs.countP (fun v => v == w) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a ha he
        have eq : a = w := beq_iff_eq.mp he
        exact hn'.1 (eq ▸ ha)
      simp [hz]
    · have hm' : w ∈ xs := by simpa [Ne.symm he] using hm
      simp [he,ih hn'.2 hm']

theorem boundedWeightMasks_count_eq_one (n cap : Nat) (w : Mask)
    (hl : w.length = n) (hw : weight w ≤ cap) :
    (boundedWeightMasks n cap).countP (fun v => v == w) = 1 :=
  countP_single_of_nodup _ _ (boundedWeightMasks_nodup n cap) ((boundedWeightMasks_mem_iff n cap w).mpr ⟨hl,hw⟩)

/-- The actual selection loop is an exact signed sum over the low masks. -/
theorem foldl_int_sum (xs : List α) (f : α → Int) (z : Int) :
    xs.foldl (fun a x => a + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    omega

theorem foldMasks_eq_boundedWeightMasks_sum (f : Mask → Int) (n cap : Nat) (z : Int) :
    foldMasks (fun w a => a + f w) n cap [] z =
      z + ((boundedWeightMasks n cap).map f).sum := by
  rw [foldMasks_eq_boundedWeightMasks_foldl]
  simpa using foldl_int_sum (boundedWeightMasks n cap) f z

/-- At cap zero the actual traversal has exactly one all-false extension. -/
theorem foldMasks_zero (f : Mask → β → β) (n : Nat) (acc : Mask) (z : β) :
    foldMasks f n 0 acc z = f (acc.reverse ++ List.replicate n false) z := by
  induction n generalizing acc with
  | zero => simp [foldMasks]
  | succ n ih =>
    simp [foldMasks, ih, List.reverse_cons, List.append_assoc, List.replicate_succ]

#print axioms foldMasks_zero
#print axioms foldMasks_eq_boundedWeightMasks_foldl
#print axioms boundedWeightMasks_mem_iff
#print axioms boundedWeightMasks_nodup
#print axioms boundedWeightMasks_count_eq_one
#print axioms foldMasks_eq_boundedWeightMasks_sum


end GIR.Counting
