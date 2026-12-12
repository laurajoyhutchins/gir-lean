import Lean

/-! Occurrence-preserving finite sums in a commutative additive monoid,
using Lean core's operation laws rather than an extra dependency. -/
namespace GIR.FiniteSums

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
  induction xs with
  | nil => simpa using sum_map_zero (β := β) ks
  | cons x xs ih =>
    obtain ⟨k,hk,he⟩ := hm x (by simp)
    have hr := ih (fun y hy => hm y (by simp [hy]))
    have hh : (ks.map fun j => (((x::xs).filter fun y => key y == some j).map f).sum) =
        ks.map (fun j => (if k == j then f x else 0) + ((xs.filter fun y => key y == some j).map f).sum) := by
      apply List.map_congr_left
      intro j _
      by_cases h : k = j <;> simp [he,h,Std.LawfulLeftIdentity.left_id]
    rw [hh,sum_map_add,sum_single ks k (f x) hn hk,hr]
    rfl

#print axioms sum_map_add
#print axioms sum_map_zero
#print axioms sum_single
#print axioms sum_swap
#print axioms sum_swap_three
#print axioms sum_partition
end GIR.FiniteSums
