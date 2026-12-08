import GIR.RobustRetrieval.Coefficient
import GIR.Geography.PlacementAdmission

/-! Structural work and intermediate operand envelopes for the closed-form
retrieval coefficient. These receipts count visits and arithmetic-loop
iterations, not bit-machine transitions or native integer operations at unit cost.
Malformed unequal-length masks return zero; they are excluded
from this polynomial-work qualification. -/
namespace GIR.Complexity
open GIR.RobustRetrieval GIR.Linear GIR.Embedding

/-- Count every invocation of the actual distance recursion. -/
def distanceReceipt : Mask → Mask → Nat × Nat
  | a::as, b::bs =>
    let out := distanceReceipt as bs
    ((if a && !b then 1 else 0) + out.1, out.2+1)
  | _, _ => (0,1)

theorem distanceReceipt_value (s t : Mask) : (distanceReceipt s t).1 = miss s t := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a s ih => cases t <;> simp [distanceReceipt, miss, ih]

theorem distanceReceipt_visits (s t : Mask) (h : s.length = t.length) :
    (distanceReceipt s t).2 = s.length+1 := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [distanceReceipt]
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have h' : s.length = t.length := by simpa using h
      simp [distanceReceipt, ih t h']

theorem miss_le_width (s t : Mask) : miss s t ≤ s.length := by
  induction s generalizing t with
  | nil => cases t <;> simp [miss]
  | cons a s ih =>
    cases t with
    | nil => simp [miss]
    | cons b t =>
      have h := ih t
      cases a <;> cases b <;> simp [miss] <;> omega

/-- Replay the actual tail-recursive statsLoop with a counter for each
multiply/divide/add iteration. -/
def statsLoopReceipt (n : Nat) : Nat → Nat → Nat × Nat → (Nat × Nat) × Nat
  | 0, _, acc => (acc,0)
  | rem+1,j,acc =>
    let next := acc.1*(n-j)/(j+1)
    let out := statsLoopReceipt n rem (j+1) (next,acc.2+next)
    (out.1,out.2+1)

theorem statsLoopReceipt_exact (n rem j : Nat) (acc : Nat × Nat) :
    statsLoopReceipt n rem j acc = (statsLoop n rem j acc,rem) := by
  induction rem generalizing j acc with
  | zero => rfl
  | succ rem ih => simp [statsLoopReceipt, statsLoop, ih]

/-- The equal-length path is charged two length scans, one distance scan,
then, only in the nonzero branch, the exact binomial iteration count.
The fixed number of other comparisons/sign/conversion operations is separate.
The units are not interchangeable with bit-machine steps. -/
def coefficientWork (s t : Mask) (d : Nat) : Option (Int × Nat) :=
  if s.length = t.length then
    let out := distanceReceipt s t
    let scans := s.length+1+(t.length+1)+out.2
    if out.1 ≤ d then some (0,scans)
    else
      let b := statsLoopReceipt (out.1-1) d 0 (1,1)
      some (tailSign d (b.1.1 : Int),scans+b.2)
  else none

theorem coefficientWork_exact (s t : Mask) (d : Nat) (h : s.length = t.length) :
    coefficientWork s t d = some (coefficientFast s t d,
      3*(s.length+1) + (if miss s t ≤ d then 0 else d)) := by
  unfold coefficientWork coefficientFast distanceCoefficient
  simp only [h, ite_true, distanceReceipt_value, distanceReceipt_visits s t h,
    statsLoopReceipt_exact, statsRun]
  split <;> congr 1 <;> congr 1 <;> omega

theorem coefficientWork_bound (s t : Mask) (d : Nat) (h : s.length = t.length) :
    ∃ w, coefficientWork s t d = some (coefficient s t d,w) ∧
      w ≤ 4*(s.length+1) := by
  rw [coefficientWork_exact s t d h, coefficientFast_eq]
  refine ⟨_,rfl,?_⟩
  have hm := miss_le_width s t
  split <;> omega

/-- At every completed binomial-loop prefix, both retained numbers are
bounded by 2^n; the multiply-before-divide numerator is bounded by n*2^n.
This controls temporary arithmetic, not just the final coefficient. -/
theorem coefficientStats_prefix (n j : Nat) :
    let a := statsLoop n j 0 (1,1)
    a.1 ≤ 2^n ∧ a.2 ≤ 2^n ∧ a.1*(n-j) ≤ 2^n*n := by
  change (statsRun n j).1 ≤ 2^n ∧ (statsRun n j).2 ≤ 2^n ∧
    (statsRun n j).1*(n-j) ≤ 2^n*n
  have h := statsRun_bounds n j
  exact ⟨h.1,h.2,Nat.mul_le_mul h.1 (Nat.sub_le _ _)⟩

/-- Every pair in every occupied copy of the actual allocator has equal
mask width. In particular the equal-width receipt applies to every allocated pair. -/
theorem placed_coefficientWork_bound (g k n d : Nat) (rows : List (List Nat))
    (b : List Slot) (hb : b ∈ copies (place g k n rows))
    (s t : Slot) (hs : s ∈ b) (ht : t ∈ b) :
    ∃ w, coefficientWork s.mask t.mask d = some (coefficient s.mask t.mask d,w) ∧
      w ≤ 4*(2*k+1) := by
  unfold copies at hb
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp hb
  have hsl := ((mem_addresses k s.mask).mp
    (place_mask_mem g k n rows s (List.mem_filter.mp hs).1)).1
  have htl := ((mem_addresses k t.mask).mp
    (place_mask_mem g k n rows t (List.mem_filter.mp ht).1)).1
  obtain ⟨w,hw,hb⟩ := coefficientWork_bound s.mask t.mask d (hsl.trans htl.symm)
  exact ⟨w,hw,by simpa [hsl] using hb⟩

example : coefficientWork [true,true,true] [false,false,false] 1 = some (2,13) := by decide
example : coefficientWork [true,true,true] [false,false,false] 3 = some (0,12) := by decide
example : coefficientWork [true,false] [false] 0 = none := by decide

#print axioms distanceReceipt_value
#print axioms distanceReceipt_visits
#print axioms miss_le_width
#print axioms statsLoopReceipt_exact
#print axioms coefficientWork_exact
#print axioms coefficientWork_bound
#print axioms coefficientStats_prefix
#print axioms placed_coefficientWork_bound
end GIR.Complexity
