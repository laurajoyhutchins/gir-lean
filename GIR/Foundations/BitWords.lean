import Lean

/-! Finite binary words, independent of their use as retrieval addresses. -/
namespace GIR.RobustRetrieval

abbrev Mask := List Bool

/-- Number of selected coordinates in a finite binary word. -/
def weight : Mask → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

theorem weight_le_length (s : Mask) : weight s ≤ s.length := by
  induction s with
  | nil => decide
  | cons a s ih => cases a <;> simp [weight] <;> omega

/-- Enumerate all binary words of a given width exactly once. -/
def words : Nat → List Mask
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem mem_words (n : Nat) (s : Mask) : s ∈ words n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih => cases s with
    | nil => simp [words]
    | cons b s => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp (fun h he => h (List.cons.inj he).2)
    · intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact Bool.noConfusion (List.cons.inj he).1

/-- Exact zero-first recurrence for every bounded-weight word domain. -/
theorem words_filter_weight_le_succ (n cap : Nat) :
    ((words (n+1)).filter (fun w => weight w ≤ cap)) =
      ((words n).filter (fun w => weight w ≤ cap)).map (false :: ·) ++
      if cap == 0 then [] else ((words n).filter (fun w => weight w ≤ cap-1)).map (true :: ·) := by
  cases cap <;> simp [words,List.filter_map,Function.comp_def,weight,Nat.add_comm 1]

end GIR.RobustRetrieval
