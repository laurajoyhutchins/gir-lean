import GIR.Algebra.ResourceInterpretation

namespace GIR.Algebra

/-- Local charge bounds only on an inductive operand domain. No cost bound
is required for malformed or unreachable operands. -/
structure ReachableCharges (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (Q : A → Prop) (B : Nat) : Prop where
  zero : Q a.zero ∧ c.zero ≤ B
  constant : ∀ w z, Q (a.constant w z) ∧ c.constant w z ≤ B
  insert : ∀ e z p, Q p → Q (a.insert e z p) ∧ c.insert e z p ≤ B
  add : ∀ p q, Q p → Q q → Q (a.add p q) ∧ c.add p q ≤ B
  neg : ∀ p, Q p → Q (a.neg p) ∧ c.neg p ≤ B
  mul : ∀ p q, Q p → Q q → Q (a.mul p q) ∧ c.mul p q ≤ B

theorem reachable_charge_interpretation (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (Q : A → Prop) (B : Nat) (h : ReachableCharges a c Q B) :
    Interpretation a (receiptAlgebra a c)
      (fun _ q => Q q.value ∧ q.charge ≤ B*q.calls.total) := by
  constructor
  · exact ⟨h.zero.1, by simpa [receiptAlgebra,AlgebraReceipt.leaf,AlgebraCalls.total] using h.zero.2⟩
  · intro w z
    exact ⟨(h.constant w z).1, by simpa [receiptAlgebra,AlgebraReceipt.leaf,AlgebraCalls.total] using (h.constant w z).2⟩
  · intro e z p q hq
    have hl := h.insert e z q.value hq.1
    refine ⟨hl.1, ?_⟩
    change q.charge + c.insert e z q.value ≤ B*(q.calls.plus {inserts := 1}).total
    rw [calls_total_plus,Nat.mul_add]
    exact Nat.add_le_add hq.2 (by simpa [AlgebraCalls.total] using hl.2)
  · intro p q r s hq hs
    have hl := h.add q.value s.value hq.1 hs.1
    refine ⟨hl.1, ?_⟩
    change q.charge+s.charge+c.add q.value s.value ≤ B*((q.calls.plus s.calls).plus {adds := 1}).total
    rw [calls_total_plus,calls_total_plus,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add hq.2 hs.2) (by simpa [AlgebraCalls.total] using hl.2)
  · intro p q hq
    have hl := h.neg q.value hq.1
    refine ⟨hl.1, ?_⟩
    change q.charge+c.neg q.value ≤ B*(q.calls.plus {negs := 1}).total
    rw [calls_total_plus,Nat.mul_add]
    exact Nat.add_le_add hq.2 (by simpa [AlgebraCalls.total] using hl.2)
  · intro p q r s hq hs
    have hl := h.mul q.value s.value hq.1 hs.1
    refine ⟨hl.1, ?_⟩
    change q.charge+s.charge+c.mul q.value s.value ≤ B*((q.calls.plus s.calls).plus {muls := 1}).total
    rw [calls_total_plus,calls_total_plus,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add hq.2 hs.2) (by simpa [AlgebraCalls.total] using hl.2)

#print axioms reachable_charge_interpretation
end GIR.Algebra
