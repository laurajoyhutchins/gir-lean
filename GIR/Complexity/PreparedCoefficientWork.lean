import GIR.Complexity.CoefficientWork
import GIR.Geography.PreparedSupport

/-! Aggregate the closed-form retrieval work over the actual occupied copies.
These counts cover the coefficient component, not the entire preparation or
finite-machine execution. -/
namespace GIR.Complexity
open GIR.Counting GIR.Embedding GIR.RobustRetrieval

/-- Number of candidate coefficient evaluations in prepare: the outer
map visits every source slot and its inner filterMap tests every slot
of the same occupied copy, even if the resulting coefficient is zero. -/
def preparedCandidateVisits (p : Placement) : Nat :=
  ((copies p).map fun b => b.length*b.length).sum

private theorem sum_square_le (bs : List (List α)) (B : Nat)
    (h : ∀ b ∈ bs, b.length ≤ B) :
    (bs.map fun b => b.length*b.length).sum ≤
      (bs.map List.length).sum * B := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := Nat.mul_le_mul_left b.length (h b (by simp))
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

theorem preparedCandidateVisits_le (p : Placement) (B : Nat)
    (h : ∀ b ∈ copies p, b.length ≤ B) :
    preparedCandidateVisits p ≤ p.slots.length*B := by
  unfold preparedCandidateVisits
  have hh := sum_square_le (copies p) B h
  rw [copies_total_length] at hh
  exact hh

theorem placedCandidateVisits_le (g k n : Nat) (rows : List (List Nat))
    (hg : 0 < g) (hv : validGraph n rows = true) :
    preparedCandidateVisits (place g k n rows) ≤ 3*n*2^(2*k) := by
  have hb := preparedCandidateVisits_le (place g k n rows) (2^(2*k))
    (fun block hblock => Nat.le_trans (place_copy_capacity g k n rows hg hv block hblock)
      (statsRun_bounds (2*k) k).1)
  have hs : (place g k n rows).slots.length = (edges rows).length := by
    rw [place_slots]
    simp
  rw [hs] at hb
  exact Nat.le_trans hb (Nat.mul_le_mul_right _ (edges_bound n rows hv))

/-- Sum the exact work receipts for every coefficient candidate in the
actual allocator. The default is unreachable: placed_coefficientWork_bound
proves that each receipt is some. This is a component of preparation,
not a receipt for all of prepareFast. -/
def placedCoefficientWork (g k n d : Nat) (rows : List (List Nat)) : Nat :=
  ((copies (place g k n rows)).map fun b =>
    (b.map fun s => (b.map fun t =>
      ((coefficientWork s.mask t.mask d).getD (0,0)).2).sum).sum).sum

private theorem sum_map_pointwise_le (xs : List α) (f h : α → Nat)
    (hb : ∀ x ∈ xs, f x ≤ h x) : (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hb x (by simp)) (ih fun y hy => hb y (List.mem_cons_of_mem _ hy))

private theorem sum_const_mul (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun x => f x*c).sum = (xs.map f).sum*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem placedCoefficientWork_le_candidates (g k n d : Nat) (rows : List (List Nat)) :
    placedCoefficientWork g k n d rows ≤
      preparedCandidateVisits (place g k n rows)*(4*(2*k+1)) := by
  unfold placedCoefficientWork preparedCandidateVisits
  rw [← sum_const_mul]
  apply sum_map_pointwise_le
  intro b hb
  have hrow (s : Slot) (hs : s ∈ b) :
      (b.map fun t => ((coefficientWork s.mask t.mask d).getD (0,0)).2).sum ≤
        b.length*(4*(2*k+1)) := by
    rw [← sum_const b]
    apply sum_map_pointwise_le
    intro t ht
    obtain ⟨w,hw,hbound⟩ := placed_coefficientWork_bound g k n d rows b hb s t hs ht
    simpa [hw] using hbound
  have h := sum_map_pointwise_le b _ (fun _ => b.length*(4*(2*k+1))) hrow
  rw [sum_const] at h
  simpa only [Nat.mul_assoc] using h

theorem placedCoefficientWork_le (g k n d : Nat) (rows : List (List Nat))
    (hg : 0 < g) (hv : validGraph n rows = true) :
    placedCoefficientWork g k n d rows ≤ (3*n*2^(2*k))*(4*(2*k+1)) :=
  Nat.le_trans (placedCoefficientWork_le_candidates g k n d rows)
    (Nat.mul_le_mul_right _ (placedCandidateVisits_le g k n rows hg hv))

#print axioms preparedCandidateVisits_le
#print axioms placedCandidateVisits_le
#print axioms placedCoefficientWork_le_candidates
#print axioms placedCoefficientWork_le
end GIR.Complexity
