import GIR.Complexity.Geography.PreparedCoefficientWork
import GIR.Complexity.Parameters.AdviceBudget
import GIR.Complexity.Parameters.UniformParameters
import Lean.Elab.Tactic.Omega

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

/-- The hintKeys implementation actually filters the full word list,
not merely the smaller retained set. -/
theorem hintKeys_candidate_count (n : Nat) :
    (words n).length = 2^n := words_length n

#print axioms signedFoldReceipt_value
#print axioms signedFoldReceipt_nodes
#print axioms statsLoopReceipt_exact
#print axioms unrankReceipt_value
#print axioms unrankReceipt_cost_le
#print axioms preparedCandidateVisits_le
#print axioms placedCandidateVisits_le
#print axioms hintKeys_candidate_count
end GIR.Complexity
