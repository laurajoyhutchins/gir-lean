import GIR.RobustRetrieval.Coefficient
import GIR.Geography.PlacementAdmission

/-! Structural receipts for canonical closed-form retrieval. Counts mask
visits and binomial-loop iterations, not bit-machine transitions. -/
namespace GIR.Complexity
open GIR.RobustRetrieval GIR.Linear GIR.Embedding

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

theorem miss_le_width (s t : Mask) : miss s t ≤ s.length :=
  Nat.le_trans (miss_le_weight s t) (weight_le_width s)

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

/-- Charge both length scans, then the distance scan and binomial loop
only if reached. Comparisons, sign, conversion and bit costs are separate. -/
def coefficientReceipt (s t : Mask) (d : Nat) : Int × Nat :=
  let lengths := s.length+1+(t.length+1)
  if s.length = t.length then
    let out := distanceReceipt s t
    let scans := lengths+out.2
    if out.1 ≤ d then (0,scans)
    else
      let b := statsLoopReceipt (out.1-1) d 0 (1,1)
      (tailSign d (b.1.1 : Int),scans+b.2)
  else (0,lengths)

theorem coefficientReceipt_value (s t : Mask) (d : Nat) :
    (coefficientReceipt s t d).1 = coefficient s t d := by
  unfold coefficientReceipt coefficient distanceCoefficient
  simp only [distanceReceipt_value,statsLoopReceipt_exact,statsRun]
  by_cases h : s.length = t.length <;> by_cases hd : miss s t ≤ d <;> simp [h,hd]

theorem coefficientReceipt_exact (s t : Mask) (d : Nat) (h : s.length = t.length) :
    coefficientReceipt s t d = (coefficient s t d,
      3*(s.length+1) + (if miss s t ≤ d then 0 else d)) := by
  unfold coefficientReceipt coefficient distanceCoefficient
  simp only [h, ite_true, distanceReceipt_value, distanceReceipt_visits s t h,
    statsLoopReceipt_exact, statsRun]
  split <;> congr 1 <;> omega

theorem coefficientReceipt_cost (s t : Mask) (d W : Nat)
    (hs : s.length ≤ W) (ht : t.length ≤ W) :
    (coefficientReceipt s t d).2 ≤ 4*(W+1) := by
  by_cases h : s.length = t.length
  · rw [coefficientReceipt_exact s t d h]
    have hm := miss_le_width s t
    split <;> omega
  · simp [coefficientReceipt,h]
    omega

theorem coefficientStats_prefix (n j : Nat) :
    let a := statsLoop n j 0 (1,1)
    a.1 ≤ 2^n ∧ a.2 ≤ 2^n ∧ a.1*(n-j) ≤ 2^n*n := by
  change (statsRun n j).1 ≤ 2^n ∧ (statsRun n j).2 ≤ 2^n ∧
    (statsRun n j).1*(n-j) ≤ 2^n*n
  have h := statsRun_bounds n j
  exact ⟨h.1,h.2,Nat.mul_le_mul h.1 (Nat.sub_le _ _)⟩

theorem placed_coefficientReceipt_cost (g k n d : Nat) (rows : List (List Nat))
    (b : List Slot) (hb : b ∈ copies (place g k n rows))
    (s t : Slot) (hs : s ∈ b) (ht : t ∈ b) :
    (coefficientReceipt s.mask t.mask d).2 ≤ 4*(2*k+1) := by
  unfold copies at hb
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp hb
  have hsl := ((mem_addresses k s.mask).mp
    (place_mask_mem g k n rows s (List.mem_filter.mp hs).1)).1
  have htl := ((mem_addresses k t.mask).mp
    (place_mask_mem g k n rows t (List.mem_filter.mp ht).1)).1
  exact coefficientReceipt_cost _ _ _ _ (Nat.le_of_eq hsl) (Nat.le_of_eq htl)

example : coefficientReceipt [true,true,true] [false,false,false] 1 = (2,13) := by decide
example : coefficientReceipt [true,true,true] [false,false,false] 3 = (0,12) := by decide
example : coefficientReceipt [true,false] [false] 0 = (0,5) := by decide
#print axioms distanceReceipt_value
#print axioms distanceReceipt_visits
#print axioms miss_le_width
#print axioms statsLoopReceipt_exact
#print axioms coefficientReceipt_value
#print axioms coefficientReceipt_exact
#print axioms coefficientReceipt_cost
#print axioms coefficientStats_prefix
#print axioms placed_coefficientReceipt_cost
end GIR.Complexity
