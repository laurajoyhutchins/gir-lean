import GIR.Geography.IncidenceBalance
import GIR.Counting.SchemeCounter

/-! Charge each actual slot to its own row and each selected remote slot
to its destination cluster exactly once. No uniform worst-cluster bound
is multiplied by the number of colors. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography

private theorem sum_ones (xs : List α) :
    (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Nat.add_comm]

theorem partition_length (xs : List α) (N : Nat) (key : α → Nat)
    (h : ∀ x ∈ xs, key x < N) :
    ((List.range N).map (fun j => (xs.filter (fun x => key x == j)).length)).sum =
      xs.length := by
  have he := weighted_partition xs (List.range N) key (fun _ => 1)
    List.nodup_range (fun x hx => List.mem_range.mpr (h x hx))
  simpa [List.countP_eq_length_filter, sum_ones] using he

/-- The exact per-row filter used by schemeClausePart partitions the
selected slot list, provided its actual row endpoints are in range. -/
theorem clause_slot_partition (s : Scheme I H) (selected : List (I × Bool))
    (h : ∀ z ∈ selected, (s.edge z.1).1 < s.predicates.length) :
    ((List.range s.predicates.length).map (fun row =>
      (selected.filter (fun e => (s.edge e.1).1 == row)).length)).sum =
      selected.length :=
  partition_length selected s.predicates.length (fun z => (s.edge z.1).1) h

private theorem remote_filter_eq (s : Scheme I H) (axis color : Nat)
    (selected : List (I × Bool)) :
    (selected.filter Prod.snd).filter
      (fun z => s.variables[(s.edge z.1).2]![axis]! == color) =
    selected.filter (fun (i,b) => b &&
      s.variables[(s.edge i).2]![axis]! == color) := by
  induction selected with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨i,b⟩
    cases b <;> simp [List.filter_cons, Bool.and_comm]

/-- The exact remote filter used by schemeClusterSum partitions just the
true-selected slots, not all incidences once for every color. -/
theorem remote_slot_partition (s : Scheme I H) (axis : Nat)
    (selected : List (I × Bool))
    (h : ∀ z ∈ selected, s.variables[(s.edge z.1).2]![axis]! < s.colors) :
    ((List.range s.colors).map (fun color =>
      (selected.filter (fun (i,b) => b &&
        s.variables[(s.edge i).2]![axis]! == color)).length)).sum =
      (selected.filter Prod.snd).length := by
  have he := partition_length (selected.filter Prod.snd) s.colors
    (fun z => s.variables[(s.edge z.1).2]![axis]!)
    (fun z hz => h z (List.mem_filter.mp hz).1)
  simpa only [remote_filter_eq] using he

theorem local_variable_partition (s : Scheme I H) (axis : Nat)
    (h : ∀ j < s.variables.length, s.variables[j]![axis]! < s.colors) :
    ((List.range s.colors).map (fun color =>
      ((List.range s.variables.length).filter
        (fun j => s.variables[j]![axis]! == color)).length)).sum =
      s.variables.length := by
  have he := partition_length (List.range s.variables.length) s.colors
    (fun j => s.variables[j]![axis]!) (fun j hj => h j (List.mem_range.mp hj))
  simpa using he

theorem local_row_partition (s : Scheme I H) (axis : Nat)
    (h : ∀ j < s.predicates.length, s.predicates[j]![axis]! < s.colors) :
    ((List.range s.colors).map (fun color =>
      ((List.range s.predicates.length).filter
        (fun j => s.predicates[j]![axis]! == color)).length)).sum =
      s.predicates.length := by
  have he := partition_length (List.range s.predicates.length) s.colors
    (fun j => s.predicates[j]![axis]!) (fun j hj => h j (List.mem_range.mp hj))
  simpa using he

#print axioms partition_length
#print axioms clause_slot_partition
#print axioms remote_slot_partition
#print axioms local_variable_partition
#print axioms local_row_partition
end GIR.Complexity
