import GIR.Complexity.Parameters.AdviceBudget
import GIR.Complexity.Parameters.UniformParameters
import Mathlib.Tactic

/-! Resource receipts for the actual preparation primitives. Counts
recursive calls and inspected candidates, not arbitrary-precision division,
list allocation or bit-machine transitions. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

/-- Same signed recursion as signedFold; count every invocation,
including unary nodes for false bits and terminal function calls. -/
def signedFoldReceipt : Mask → (Mask → Int) → Int × Nat
  | [], f => (f [],1)
  | false::s, f =>
    let out := signedFoldReceipt s (fun u => f (false::u))
    (out.1,out.2+1)
  | true::s, f =>
    let l := signedFoldReceipt s (fun u => f (false::u))
    let r := signedFoldReceipt s (fun u => f (true::u))
    (l.1-r.1,1+l.2+r.2)

theorem signedFoldReceipt_value (s : Mask) (f : Mask → Int) :
    (signedFoldReceipt s f).1 = signedFold s f := by
  induction s generalizing f with
  | nil => rfl
  | cons b s ih => cases b <;> simp [signedFoldReceipt,signedFold,ih]

theorem signedFoldReceipt_nodes (s : Mask) (f : Mask → Int) :
    (signedFoldReceipt s f).2 + 1 ≤ 2^(s.length+1) := by
  induction s generalizing f with
  | nil => simp [signedFoldReceipt]
  | cons b s ih =>
    have hl := ih (fun u => f (false::u))
    have hr := ih (fun u => f (true::u))
    cases b <;> simp only [signedFoldReceipt,List.length_cons,Nat.pow_succ] <;> omega

/-- Actual coefficient evaluation, with no zero-coefficient shortcut
in its cost. Both successful and discarded filterMap candidates count. -/
def coefficientReceipt (s t : Mask) (d : Nat) : Int × Nat :=
  signedFoldReceipt s fun u => if weight u ≤ d then 0 else
    if disjoint u t && decide (d < miss s t) then 1 else 0

theorem coefficientReceipt_correct (s t : Mask) (d : Nat) :
    (coefficientReceipt s t d).1 = GIR.Linear.coefficient s t d ∧
    (coefficientReceipt s t d).2+1 ≤ 2^(s.length+1) :=
  ⟨signedFoldReceipt_value _ _,signedFoldReceipt_nodes _ _⟩

/-- A receipt for the exact tail-recursive binomial stats loop. Its
charge is one multiply/divide/add iteration, not unit-cost division. -/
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
  | succ rem ih => simp [statsLoopReceipt,statsLoop,ih]

/-- The actual unrank branch, with one charge for each bit decision and
j charges for the statsRun n j call at that branch. -/
def unrankReceipt : Nat → Nat → Nat → Mask × Nat
  | 0,_,_ => ([],0)
  | n+1,j,r =>
    let z := (statsRun n j).1
    let out := if r < z then unrankReceipt n j r
      else unrankReceipt n (j-1) (r-z)
    (decide (z ≤ r)::out.1, out.2+j+1)

theorem unrankReceipt_value (n j r : Nat) :
    (unrankReceipt n j r).1 = unrank n j r := by
  induction n generalizing j r with
  | zero => rfl
  | succ n ih =>
    by_cases h : r < (statsRun n j).1
    · simp [unrankReceipt,unrank,h,ih,Nat.not_le.mpr h]
    · simp [unrankReceipt,unrank,h,ih,Nat.le_of_not_gt h]

theorem unrankReceipt_cost_le (n j r : Nat) :
    (unrankReceipt n j r).2 ≤ n*(j+1) := by
  induction n generalizing j r with
  | zero => simp [unrankReceipt]
  | succ n ih =>
    by_cases h : r < (statsRun n j).1
    · simp only [unrankReceipt,h,ite_true,Nat.add_mul,Nat.one_mul]
      have hh := ih j r
      omega
    · simp only [unrankReceipt,h,ite_false,Nat.add_mul,Nat.one_mul]
      have hh := ih (j-1) (r-(statsRun n j).1)
      have hm := Nat.mul_le_mul_left n (show j-1+1 ≤ j+1 by omega)
      omega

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
    (fun block hblock => (place_copy_capacity g k n rows hg hv block hblock).trans
      (statsRun_bounds (2*k) k).1)
  have hs : (place g k n rows).slots.length = (edges rows).length := by
    rw [place_slots]
    simp
  rw [hs] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (edges_bound n rows hv))

/-- The hintKeys implementation actually filters the full word list,
not merely the smaller retained set. -/
theorem hintKeys_candidate_count (n : Nat) :
    (words n).length = 2^n := words_length n

#print axioms signedFoldReceipt_value
#print axioms signedFoldReceipt_nodes
#print axioms coefficientReceipt_correct
#print axioms statsLoopReceipt_exact
#print axioms unrankReceipt_value
#print axioms unrankReceipt_cost_le
#print axioms preparedCandidateVisits_le
#print axioms placedCandidateVisits_le
#print axioms hintKeys_candidate_count
end GIR.Complexity
