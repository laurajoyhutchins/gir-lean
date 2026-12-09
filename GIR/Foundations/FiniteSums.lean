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
private theorem sum_single (ks : List Nat) (a : Nat) (v : β)
    (hn : ks.Nodup) (hm : a ∈ ks) :
    (ks.map fun i => if a = i then v else 0).sum = v := by
  induction ks with
  | nil => simp at hm
  | cons i ks ih =>
    have hh := List.nodup_cons.mp hn
    by_cases h : a = i
    · subst i
      have he : (ks.map fun i => if a = i then v else 0) = ks.map (fun _ => (0 : β)) := by
        apply List.map_congr_left
        intro i hi
        have hne : a ≠ i := fun h => hh.1 (h ▸ hi)
        simp [hne]
      simp [he,sum_map_zero,Std.LawfulRightIdentity.right_id]
    · have hm' : a ∈ ks := by simpa [h] using hm
      simp [h,ih hh.2 hm',Std.LawfulLeftIdentity.left_id]

/-- Partition by a duplicate-free key domain. Every occurrence retains its
    original weight, including repeated entries and negative weights. -/
theorem sum_partition (xs : List α) (ks : List Nat) (key : α → Option Nat)
    (f : α → β) (hn : ks.Nodup)
    (hm : ∀ x ∈ xs, ∃ k ∈ ks, key x = some k) :
    (ks.map fun j => ((xs.filter fun x => key x == some j).map f).sum).sum = (xs.map f).sum := by
  induction xs with
  | nil => simpa using sum_map_zero (β := β) ks
  | cons x xs ih =>
    obtain ⟨k,hk,he⟩ := hm x (by simp)
    have hr := ih (fun y hy => hm y (by simp [hy]))
    have hh : (ks.map fun j => (((x::xs).filter fun y => key y == some j).map f).sum) =
        ks.map (fun j => (if k = j then f x else 0) + ((xs.filter fun y => key y == some j).map f).sum) := by
      apply List.map_congr_left
      intro j _
      by_cases h : k = j <;> simp [he,h,Std.LawfulLeftIdentity.left_id]
    rw [hh,sum_map_add,sum_single ks k (f x) hn hk,hr]
    rfl

/-- Filtering is weighting by the indicator of the selected occurrences. -/
theorem sum_filter_weight (xs : List α) (keep : α → Bool) (f : α → β) :
    ((xs.filter keep).map f).sum =
      (xs.map fun x => if keep x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [h, ih, Std.LawfulLeftIdentity.left_id]

/-- Total keys are the special case of the existing optional-key partition. -/
theorem sum_partition_total (xs : List α) (ks : List Nat) (key : α → Nat)
    (f : α → β) (hn : ks.Nodup) (hm : ∀ x ∈ xs, key x ∈ ks) :
    (ks.map fun j => ((xs.filter fun x => key x == j).map f).sum).sum = (xs.map f).sum := by
  simpa using sum_partition xs ks (fun x => some (key x)) f hn
    (fun x hx => ⟨key x, hm x hx, rfl⟩)

/-- Partition only the selected occurrences, retaining arbitrary weights. -/
theorem sum_partition_filtered (xs : List α) (ks : List Nat) (keep : α → Bool)
    (key : α → Nat) (f : α → β) (hn : ks.Nodup)
    (hm : ∀ x ∈ xs.filter keep, key x ∈ ks) :
    (ks.map fun j => ((xs.filter fun x => keep x && key x == j).map f).sum).sum =
      ((xs.filter keep).map f).sum := by
  have he : ∀ j : Nat,
      xs.filter (fun x => keep x && key x == j) =
        (xs.filter keep).filter (fun x => key x == j) := by
    intro j
    simp only [List.filter_filter]
    congr 1
    funext x
    simp [Bool.and_comm]
  calc
    _ = (ks.map fun j => (((xs.filter keep).filter fun x => key x == j).map f).sum).sum := by
      simp only [he]
    _ = _ := sum_partition_total (xs.filter keep) ks key f hn hm

theorem sum_const_nat (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

#print axioms sum_partition_filtered
#print axioms sum_filter_weight
#print axioms sum_map_add
#print axioms sum_map_zero
#print axioms sum_partition
end GIR.FiniteSums
