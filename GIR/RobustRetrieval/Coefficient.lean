import GIR.RobustRetrieval.Linear

/-! Replace the retrieval coefficient's signed subset enumeration by a
single distance computation and exact consecutive-binomial arithmetic.
The original decoder remains the reference; the total wrapper preserves
even the behavior on unequal-length masks. -/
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

private theorem tailSign_eq (d : Nat) (z : Int) :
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

def coefficientFast (s t : Mask) (d : Nat) : Int :=
  if s.length = t.length then
    let r := miss s t
    if r ≤ d then 0
    else tailSign d ((statsRun (r-1) d).1 : Int)
  else coefficient s t d

theorem coefficientFast_eq (s t : Mask) (d : Nat) :
    coefficientFast s t d = coefficient s t d := by
  by_cases hl : s.length = t.length
  · by_cases h : miss s t ≤ d
    · simp [coefficientFast, hl, h, coefficient_zero_near _ _ _ h]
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
        simp [coefficientFast, hl, hr, h', statsRun_correct, tailSign_eq]
  · simp [coefficientFast, hl]

example : coefficientFast [true,true,true] [false,false,false] 0 = -1 := by decide
example : coefficientFast [true,true,true] [false,false,false] 1 = 2 := by decide
example : coefficientFast [true,true,true] [false,false,false] 2 = -1 := by decide
example : coefficientFast [true,true,true] [false,false,false] 3 = 0 := by decide
example : coefficientFast [true,true] [false,true] 0 = -1 := by decide
example : coefficientFast [true,false] [false] 0 = coefficient [true,false] [false] 0 := by decide
example : coefficientFast [] [] 0 = 0 := by decide

#print axioms coefficientFast_eq
end GIR.Linear
