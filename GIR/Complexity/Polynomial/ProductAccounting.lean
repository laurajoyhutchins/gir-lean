/- Port of original MIT-licensed research: QueryStreamConstructiveLeaf.lean, revision 446b4bdc36340eea298111b1ce37e304cf19ae95, blob e29755a00ef470edde3fa8a0cf564fc4743247c1. See docs/milestones/prior-research.md. -/
import GIR.Algebra.Evaluation
import Lean.Elab.Tactic.Omega

/-! Adapt the historical represented product receipt to the actual left fold
used by GIR.Algebra.product. The callback's receipt is a parameter, not
a proved bit cost; the result counts exactly the supplied costs plus one
fold step per factor. -/
namespace GIR.Complexity

def productFoldRun (mulRun : C → C → C × Nat) : C → List C → C × Nat
  | acc, [] => (acc, 0)
  | acc, a :: as =>
    let out := mulRun acc a
    let rest := productFoldRun mulRun out.1 as
    (rest.1, out.2 + 1 + rest.2)

theorem productFoldRun_value (mulRun : C → C → C × Nat)
    (mul : C → C → C) (h : ∀ a b, (mulRun a b).1 = mul a b)
    (acc : C) (as : List C) :
    (productFoldRun mulRun acc as).1 = as.foldl mul acc := by
  induction as generalizing acc with
  | nil => rfl
  | cons a as ih =>
    simp only [productFoldRun, List.foldl_cons, ih, h]

theorem productFoldRun_cost_le (mulRun : C → C → C × Nat)
    (B : Nat) (h : ∀ a b, (mulRun a b).2 ≤ B)
    (acc : C) (as : List C) :
    (productFoldRun mulRun acc as).2 ≤ (B+1)*as.length := by
  induction as generalizing acc with
  | nil => simp [productFoldRun]
  | cons a as ih =>
    have hb := h acc a
    have hr := ih (mulRun acc a).1
    simp only [productFoldRun, List.length_cons, Nat.mul_succ]
    omega

open GIR.Algebra in
theorem product_receipt_value (mulRun : Poly → Poly → Poly × Nat)
    (h : ∀ a b, (mulRun a b).1 = mul a b) (u : Nat) (ps : List Poly) :
    (productFoldRun mulRun (scalar u 1) ps).1 = product u ps :=
  productFoldRun_value mulRun mul h _ _

#print axioms productFoldRun_value
#print axioms productFoldRun_cost_le
#print axioms product_receipt_value
end GIR.Complexity
