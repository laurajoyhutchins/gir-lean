import GIR.RobustRetrieval.Linear

/-! Replace the retrieval coefficient's signed subset enumeration by a
single distance computation and exact consecutive-binomial arithmetic.
The original decoder remains the reference; the total wrapper preserves
the zero value on unequal-length masks without subset traversal. -/
namespace GIR.Linear
open GIR.RobustRetrieval

private def weightFold : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | r+1, f => weightFold r f - weightFold r (fun j => f (1+j))

private theorem weightFold_eq (s t : Mask) (f : Nat → Int)
    (hl : s.length = t.length) :
    signedFold s (fun u => if disjoint u t then f (weight u) else 0) =
      weightFold (miss s t) f := by
  induction s generalizing t f with
  | nil =>
    cases t <;> simp_all [signedFold, disjoint, weight, miss, weightFold]
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have h : s.length = t.length := by simpa using hl
      cases a <;> cases b
      · simpa [signedFold, disjoint, weight, miss] using ih t f h
      · simpa [signedFold, disjoint, weight, miss] using ih t f h
      · simp only [signedFold, disjoint, Bool.false_and, Bool.not_false,
          Bool.true_and, weight, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, miss]
        rw [ih t f h, ih t (fun j => f (1+j)) h]
        rw [Nat.add_comm 1 (miss s t)]
        rfl
      · simpa [signedFold, disjoint, weight, miss, fold_zero] using ih t f h

private theorem weightFold_one (r : Nat) :
    weightFold (r+1) (fun _ => 1) = 0 := by
  change weightFold r (fun _ => 1) - weightFold r (fun _ => 1) = 0
  exact Int.sub_self _

private theorem weightFold_tail (r d : Nat) :
    weightFold (r+1) (fun j => if d < j then 1 else 0) =
      (-1 : Int)^(d+1) * (binom r d : Int) := by
  induction r generalizing d with
  | zero =>
    cases d with
    | zero => simp [weightFold, binom]
    | succ d => simp [weightFold, binom, show ¬ d+1 < 1 by omega]
  | succ r ih =>
    cases d with
    | zero =>
      have hshift : (fun j : Nat => if 0 < 1+j then (1 : Int) else 0) =
          (fun _ => 1) := by
        funext j
        simp
      change weightFold (r+1) (fun j => if 0 < j then 1 else 0) -
        weightFold (r+1) (fun j => if 0 < 1+j then 1 else 0) = _
      rw [hshift, weightFold_one, ih 0]
      simp [binom_zero]
    | succ d =>
      have hshift : (fun j : Nat => if d+1 < 1+j then (1 : Int) else 0) =
          (fun j => if d < j then 1 else 0) := by
        funext j
        have he : d+1 < 1+j ↔ d < j := by omega
        simp [he]
      change weightFold (r+1) (fun j => if d+1 < j then 1 else 0) -
        weightFold (r+1) (fun j => if d+1 < 1+j then 1 else 0) = _
      rw [hshift, ih (d+1), ih d]
      rw [show binom (r+1) (d+1) = binom r d + binom r (d+1) by rfl]
      rw [Int.natCast_add, Int.mul_add, Int.pow_succ (-1) (d+1)]
      simp [Int.mul_neg, Int.neg_mul]
      omega

/-- The executable sign needs only one parity test, not integer powering. -/
def tailSign (d : Nat) (z : Int) : Int := if d % 2 = 0 then -z else z

theorem tailSign_eq (d : Nat) (z : Int) :
    tailSign d z = (-1 : Int)^(d+1) * z := by
  have hpow : (-1 : Int)^(d+1) = if d % 2 = 0 then -1 else 1 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Int.pow_succ, ih]
      by_cases h : d % 2 = 0
      · have h' : (d+1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (d+1) % 2 = 0 := by omega
        simp [h, h']
  rw [hpow]
  by_cases h : d % 2 = 0 <;> simp [tailSign, h]

/-- The signed upper binomial tail depends only on distance and cutoff. -/
def distanceCoefficient (r d : Nat) : Int :=
  if r ≤ d then 0 else tailSign d ((statsRun (r-1) d).1 : Int)

/-- Unequal-length masks have no disjoint subset of the required length. -/
theorem coefficient_zero_mismatched (s t : Mask) (d : Nat)
    (h : s.length ≠ t.length) : coefficient s t d = 0 := by
  unfold coefficient
  rw [show signedFold s (fun u => if weight u ≤ d then (0 : Int) else
        if disjoint u t && decide (d < miss s t) then 1 else 0) =
      signedFold s (fun _ => 0) from ?_]
  · exact fold_zero s
  · apply fold_congr
    intro u hu
    have hdis : disjoint u t = false := by
      have hlen := subset_length u s hu
      cases hd : disjoint u t
      · rfl
      · have ht : u.length = t.length := by
          clear hu hlen h
          induction u generalizing t with
          | nil => cases t <;> simp_all [disjoint]
          | cons a u ih =>
            cases t with
            | nil => simp [disjoint] at hd
            | cons b t =>
              have hh := (Bool.and_eq_true_iff.mp hd).2
              simp [ih t hh]
        exact False.elim (h (hlen.symm.trans ht))
    simp [hdis]

/-- Total closed-form coefficient, without a reference fallback. -/
def coefficientFast (s t : Mask) (d : Nat) : Int :=
  if s.length = t.length then distanceCoefficient (miss s t) d else 0

theorem coefficientFast_eq (s t : Mask) (d : Nat) :
    coefficientFast s t d = coefficient s t d := by
  by_cases hl : s.length = t.length
  · by_cases h : miss s t ≤ d
    · simp [coefficientFast, distanceCoefficient, hl, h, coefficient_zero_near _ _ _ h]
    · have hd : d < miss s t := by omega
      have he : (fun u : Mask => if weight u ≤ d then (0 : Int) else
          if disjoint u t && decide (d < miss s t) then 1 else 0) =
          (fun u => if disjoint u t then (if d < weight u then 1 else 0) else 0) := by
        funext u
        by_cases hu : weight u ≤ d
        · have hn : ¬ d < weight u := by omega
          simp [hu, hn]
        · have hp : d < weight u := by omega
          simp [hu, hp, hd]
      unfold coefficient
      rw [he, weightFold_eq s t (fun j => if d < j then 1 else 0) hl]
      cases hr : miss s t with
      | zero => omega
      | succ r =>
        have h' : ¬ r+1 ≤ d := by omega
        rw [weightFold_tail]
        simp [coefficientFast, distanceCoefficient, hl, hr, h', statsRun_correct, tailSign_eq]
  · simp [coefficientFast, hl, coefficient_zero_mismatched _ _ _ hl]

/-- Canonical closed form for the original mathematical coefficient. -/
theorem coefficient_closed (s t : Mask) (d : Nat) :
    coefficient s t d =
      if s.length = t.length then
        if miss s t ≤ d then 0 else (-1 : Int)^(d+1) * (binom (miss s t-1) d : Int)
      else 0 := by
  rw [← coefficientFast_eq]
  simp [coefficientFast, distanceCoefficient, tailSign_eq, statsRun_correct]

/-- Exact absolute coefficient, including the zero branch. -/
theorem coefficient_abs (s t : Mask) (d : Nat) :
    (coefficient s t d).natAbs =
      if s.length = t.length ∧ d < miss s t then binom (miss s t-1) d else 0 := by
  rw [← coefficientFast_eq]
  by_cases hl : s.length = t.length
  · by_cases hd : d < miss s t
    · have h : ¬ miss s t ≤ d := by omega
      simp [coefficientFast, distanceCoefficient, hl, hd, h, statsRun_correct, tailSign]
      split <;> simp
    · have h : miss s t ≤ d := by omega
      simp [coefficientFast, distanceCoefficient, hl, hd, h]
  · simp [coefficientFast, hl]

theorem coefficient_nonzero_iff (s t : Mask) (d : Nat) :
    coefficient s t d ≠ 0 ↔ s.length = t.length ∧ d < miss s t := by
  have he := coefficient_abs s t d
  by_cases h : s.length = t.length ∧ d < miss s t
  · have hp := binom_pos (miss s t-1) d (by omega : d ≤ miss s t-1)
    simp [h] at he ⊢
    omega
  · simp [h] at he ⊢
    omega

/-- Nonzero coefficients share the same parity sign. -/
theorem coefficient_signed_magnitude (s t : Mask) (d : Nat) :
    coefficient s t d = tailSign d ((coefficient s t d).natAbs : Int) := by
  rw [← coefficientFast_eq]
  by_cases hl : s.length = t.length <;> by_cases hd : miss s t ≤ d <;>
    by_cases hp : d % 2 = 0 <;> simp [coefficientFast, distanceCoefficient, tailSign, hl, hd, hp]

/-- Equal-weight, equal-width masks give a symmetric coefficient matrix. -/
theorem coefficient_symmetric (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (hw : weight s = weight t) :
    coefficient s t d = coefficient t s d := by
  have h := weight_miss s t hl
  have hm : miss s t = miss t s := by omega
  rw [← coefficientFast_eq s t d, ← coefficientFast_eq t s d]
  unfold coefficientFast
  rw [ite_eq_left hl, ite_eq_left hl.symm, hm]

/-- Binomial bound expressed in the actual directed distance, not mask width. -/
theorem coefficient_abs_le_distance (s t : Mask) (d : Nat) :
    (coefficient s t d).natAbs ≤ 2^(miss s t-1) := by
  rw [coefficient_abs]
  split
  · have h := (statsRun_bounds (miss s t-1) d).1
    rw [statsRun_correct] at h
    exact h
  · exact Nat.zero_le _

theorem miss_le_weight (s t : Mask) : miss s t ≤ weight s := by
  induction s generalizing t with
  | nil => cases t <;> simp [miss, weight]
  | cons a s ih =>
    cases t with
    | nil => simp [miss]
    | cons b t =>
      have h := ih t
      cases a <;> cases b <;> simp [miss, weight] <;> omega

theorem weight_le_width (s : Mask) : weight s ≤ s.length := by
  induction s with
  | nil => decide
  | cons a s ih => cases a <;> simp [weight] <;> omega

/-- For a weight-k retrieval address the nonzero magnitude is at most
2^(k-1), independently of the ambient mask width. -/
theorem coefficient_abs_le_weight (s t : Mask) (d : Nat) :
    (coefficient s t d).natAbs ≤ 2^(weight s-1) :=
  Nat.le_trans (coefficient_abs_le_distance s t d)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (miss_le_weight s t) 1))

theorem coefficient_abs_le_width (s t : Mask) (d : Nat) :
    (coefficient s t d).natAbs ≤ 2^s.length :=
  Nat.le_trans (coefficient_abs_le_weight s t d)
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.sub_le _ _) (weight_le_width s)))

#print axioms coefficient_abs_le_weight
#print axioms coefficient_abs_le_width

/-- Exact recovery with the distance-based operator as the only coefficient
expression. No subset recurrence is needed downstream of this theorem. -/
theorem recover_distance (db : List Mask) (s : Mask) (d : Nat) (value : Mask → Int)
    (hn : db.Nodup) (hs : s ∈ db)
    (hw : ∀ t ∈ db, s.length = t.length ∧ weight s = weight t) :
    constant s d (hintAt db value) +
      (db.map fun t => distanceCoefficient (miss s t) d * value t).sum = value s := by
  have he : (db.map fun t => distanceCoefficient (miss s t) d * value t) =
      db.map (fun t => coefficient s t d * value t) := by
    apply List.map_congr_left
    intro t ht
    have h := (hw t ht).1
    have hf := coefficientFast_eq s t d
    rw [coefficientFast, ite_eq_left h] at hf
    rw [hf]
  rw [he]
  exact recover_linear db s d value hn hs hw

#print axioms coefficient_abs_le_distance
#print axioms recover_distance

#print axioms coefficient_zero_mismatched
#print axioms coefficient_closed
#print axioms coefficient_abs
#print axioms coefficient_nonzero_iff
#print axioms coefficient_signed_magnitude
#print axioms coefficient_symmetric

example : coefficientFast [true,true,true] [false,false,false] 0 = -1 := by decide
example : coefficientFast [true,true,true] [false,false,false] 1 = 2 := by decide
example : coefficientFast [true,true,true] [false,false,false] 2 = -1 := by decide
example : coefficientFast [true,true,true] [false,false,false] 3 = 0 := by decide
example : coefficientFast [true,true] [false,true] 0 = -1 := by decide
example : coefficientFast [true,false] [false] 0 = coefficient [true,false] [false] 0 := by decide
example : coefficientFast [] [] 0 = 0 := by decide

#print axioms coefficientFast_eq
end GIR.Linear
