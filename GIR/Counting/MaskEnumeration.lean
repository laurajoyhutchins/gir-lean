import GIR.Counting.Algorithm

/-! Exact traversal of low-weight selections. The enumeration below is a
proof specification, not runtime storage. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def lowMasks : Nat → Nat → List Mask
  | 0,_ => [[]]
  | n+1,cap => (lowMasks n cap).map (false :: ·) ++
      if cap == 0 then [] else (lowMasks n (cap-1)).map (true :: ·)

theorem foldMasks_spec (f : Mask → β → β) (n cap : Nat) (acc : Mask) (z : β) :
    foldMasks f n cap acc z =
      (lowMasks n cap).foldl (fun a w => f (acc.reverse ++ w) a) z := by
  induction n generalizing cap acc z with
  | zero => simp [foldMasks,lowMasks]
  | succ n ih =>
    by_cases hc : cap = 0
    · subst cap
      simp [foldMasks,lowMasks,ih,List.foldl_map,List.reverse_cons,List.append_assoc]
    · simp [foldMasks,lowMasks,hc,ih,List.foldl_map,List.reverse_cons,List.append_assoc]

theorem lowMasks_mem (n cap : Nat) (w : Mask) :
    w ∈ lowMasks n cap ↔ w.length = n ∧ weight w ≤ cap := by
  induction n generalizing cap w with
  | zero => cases w <;> simp [lowMasks,weight]
  | succ n ih =>
    cases w with
    | nil => simp [lowMasks]
    | cons b w =>
      cases b <;> by_cases hc : cap = 0 <;>
        simp [lowMasks,hc,ih,weight] <;> omega

theorem lowMasks_nodup (n cap : Nat) : (lowMasks n cap).Nodup := by
  induction n generalizing cap with
  | zero => simp [lowMasks]
  | succ n ih =>
    have hm (b : Bool) (c : Nat) : ((lowMasks n c).map (b :: ·)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp (ih c)).imp
        (fun h he => h (List.cons.inj he).2)
    by_cases hc : cap = 0
    · simpa [lowMasks,hc] using hm false cap
    · simp only [lowMasks,hc,beq_iff_eq,ite_false]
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

theorem lowMasks_once (n cap : Nat) (w : Mask)
    (hl : w.length = n) (hw : weight w ≤ cap) :
    (lowMasks n cap).countP (fun v => v == w) = 1 :=
  countP_single_of_nodup _ _ (lowMasks_nodup n cap) ((lowMasks_mem n cap w).mpr ⟨hl,hw⟩)

/-- The actual selection loop is an exact signed sum over the low masks. -/
theorem foldl_int_sum (xs : List α) (f : α → Int) (z : Int) :
    xs.foldl (fun a x => a + f x) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    omega

theorem foldMasks_sum (f : Mask → Int) (n cap : Nat) (z : Int) :
    foldMasks (fun w a => a + f w) n cap [] z =
      z + ((lowMasks n cap).map f).sum := by
  rw [foldMasks_spec]
  simpa using foldl_int_sum (lowMasks n cap) f z

#print axioms foldMasks_spec
#print axioms lowMasks_mem
#print axioms lowMasks_nodup
#print axioms lowMasks_once
#print axioms foldMasks_sum

end GIR.Counting
