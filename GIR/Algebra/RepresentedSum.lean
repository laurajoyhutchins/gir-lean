/- Port of original MIT-licensed research: QueryStreamConstructiveSignatures.lean, revision 446b4bdc36340eea298111b1ce37e304cf19ae95, blob 29592fece18b323e18f33e3f5d7b49a4afca6f67. See docs/milestones/prior-research.md. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Generic represented addition extracted from the historical tuple visitor.
There is no dependence on tuple signatures or the old quotient ring. -/
namespace GIR.Algebra
open scoped BigOperators
variable {C M : Type*} [AddCommMonoid M]

def codeSum (zero : C) (add : C → C → C) : List C → C
  | [] => zero
  | c :: cs => add c (codeSum zero add cs)

theorem codeSum_decode (zero : C) (add : C → C → C) (decode : C → M)
    (hz : decode zero = 0) (ha : ∀ a b, decode (add a b) = decode a + decode b)
    (xs : List C) : decode (codeSum zero add xs) = (xs.map decode).sum := by
  induction xs with
  | nil => exact hz
  | cons c cs ih => simp only [codeSum, ha, ih, List.map_cons, List.sum_cons]

theorem codeSum_ofFn_decode {k : ℕ} (zero : C) (add : C → C → C)
    (decode : C → M) (hz : decode zero = 0)
    (ha : ∀ a b, decode (add a b) = decode a + decode b) (f : Fin k → C) :
    decode (codeSum zero add (List.ofFn f)) = ∑ i, decode (f i) := by
  rw [codeSum_decode zero add decode hz ha, List.map_ofFn, List.sum_ofFn]
  rfl
#print axioms codeSum_decode
#print axioms codeSum_ofFn_decode
end GIR.Algebra
