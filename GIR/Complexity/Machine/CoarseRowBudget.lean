import GIR.Complexity.Machine.CoarsePairSimulation
import GIR.Complexity.Asymptotics.CoarseRowArithmetic
import GIR.Complexity.Machine.MeasuredPolynomialFold

/-! Numerical bridge to the measured framed-row allowance in #176.
The inner execution/refinement is owned by that workstream; this file
does not redefine its commands or assume the outer callback is proved. -/
namespace GIR.Complexity.CoarseSimulation
open GIR.Counting GIR.Algebra GIR.Scheme MeasuredPolynomialFold
open OAI.Algorithms.SubexponentialSAT
open ProgramEncoding

/-- Exact numerical allowance of the physical right-archive replay and
ordered inner iterator, including the left-archive copy per pair. -/
theorem framed_row_budget_le (H W C D L K N A M : Nat) (q : Poly)
    (hH : H ≤ M) (hW : W ≤ M) (hC : C ≤ M) (hD : D ≤ M)
    (hL : L ≤ M) (hK : K ≤ M) (hN : N ≤ M) (hA : A ≤ M)
    (hq : q.length ≤ M) (hwidth : ∀ x ∈ q, (encodeTerm x).length ≤ M) :
    8+7*(encodeRecords (q.map encodeTerm)).length+
      MeasuredPolynomialFold.budget encodeTerm
        (fun _ => 7*A+8+MeasuredPairInsertion.allowance H W C D L K N) q
      ≤ 20000*(M+1)^4 := by
  let P := MeasuredPairInsertion.allowance H W C D L K N
  have hP : P ≤ 10000*(M+1)^3 :=
    pair_allowance_le H W C D L K N M hH hW hC hD hL hK hN
  have harchive : (encodeRecords (q.map encodeTerm)).length ≤ 1+(2*M+2)*q.length := by
    have hh := encodeRecords_length_le (q.map encodeTerm) M (by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact hwidth x hx)
    simpa only [List.length_map] using hh
  have hfold : MeasuredPolynomialFold.budget encodeTerm (fun _ => 7*A+8+P) q ≤
      (6*M+(7*A+8+P)+7)*q.length :=
    MeasuredPolynomialFold.budget_le encodeTerm (fun _ => 7*A+8+P)
      q M (7*A+8+P) hwidth (fun _ _ => Nat.le_refl _)
  calc
    _ ≤ 8+7*(1+(2*M+2)*q.length)+(6*M+(7*A+8+P)+7)*q.length :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 harchive) 8) hfold
    _ ≤ _ := row_budget_arithmetic M A q.length P hA hq hP

/-- The exact outer-iterator budget once the complete measured row
callback (including its own cleanup) supplies a common quartic allowance.
This is a numerical implication, not a claim about an unproved command. -/
theorem outer_fold_budget_le (p : Poly) (rowCost : Term → Nat) (M C : Nat)
    (hp : p.length ≤ M)
    (hwidth : ∀ x ∈ p, (encodeTerm x).length ≤ M)
    (hcost : ∀ x ∈ p, rowCost x ≤ C*(M+1)^4) :
    3+MeasuredPolynomialFold.budget encodeTerm rowCost p ≤ (C+16)*(M+1)^5 := by
  have hf := MeasuredPolynomialFold.budget_le encodeTerm rowCost p M
    (C*(M+1)^4) hwidth hcost
  exact (Nat.add_le_add_left hf 3).trans (outer_budget_arithmetic M p.length C hp)

#print axioms framed_row_budget_le
#print axioms outer_fold_budget_le
end GIR.Complexity.CoarseSimulation
