import GIR.Complexity.Polynomial.OperationReceiptCore
import GIR.Counting.ResourceInterpretation

/-! Bridge #8's structural list receipts to the shared contraction. Only
insertion visits and fold transitions (plus explicitly labeled negation
visits) are charged. This is not a finite-alphabet execution theorem. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

/-- Structural receipt construction parameterized by the two operations
that differ between native and projected insertion. The shared addition
and negation remain unchanged. -/
def structuralCharges
    (ins : Exponent → Int → Poly → Poly × Nat)
    (times : Poly → Poly → Poly × Nat) : AlgebraCharges Poly :=
  ⟨0, fun w z => (ins (List.replicate w 0) z []).2,
    fun e z p => (ins e z p).2,
    fun p q => (addReceipt p q).2, List.length,
    fun p q => (times p q).2, List.length⟩

/-- One replay implementation, using the actual output of each receipt. -/
def structuralReplayAlgebra
    (ins : Exponent → Int → Poly → Poly × Nat)
    (times : Poly → Poly → Poly × Nat) : MarkedAlgebra (AlgebraReceipt Poly) :=
  ⟨AlgebraReceipt.leaf List.length [] {zeros := 1} 0,
    fun w z =>
      let r := ins (List.replicate w 0) z []
      AlgebraReceipt.leaf List.length r.1 {constants := 1} r.2,
    fun e z p =>
      let r := ins e z p.value
      AlgebraReceipt.unary List.length p r.1 {inserts := 1} r.2,
    fun p q =>
      let r := addReceipt p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {adds := 1} r.2,
    fun p => AlgebraReceipt.unary List.length p (neg p.value) {negs := 1} p.value.length,
    fun p q =>
      let r := times p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {muls := 1} r.2⟩

/-- Replay is correct for any insertion and product receipt implementing
the selected backend. All charges are precisely the original structural
charges; the hypothesis does not assert bit cost. -/
theorem structuralReplay_interpretation
    (ins : Exponent → Int → Poly → Poly × Nat)
    (times : Poly → Poly → Poly × Nat)
    (insert : Exponent → Int → Poly → Poly) (mulOp : Poly → Poly → Poly)
    (hi : ∀ e z p, (ins e z p).1 = insert e z p)
    (hm : ∀ p q, (times p q).1 = mulOp p q) :
    Interpretation (structuralReplayAlgebra ins times)
      (receiptAlgebra ⟨[], fun w z => insert (List.replicate w 0) z [],
        insert, add, neg, mulOp⟩ (structuralCharges ins times)) Eq := by
  constructor
  · rfl
  · intro w z
    simp [structuralReplayAlgebra, receiptAlgebra, structuralCharges, hi]
  · intro e z p q h
    subst q
    simp [structuralReplayAlgebra, receiptAlgebra, structuralCharges, hi]
  · intro p q r s hp hr
    subst q; subst s
    simp [structuralReplayAlgebra, receiptAlgebra, structuralCharges, addReceipt_value]
  · intro p q h; subst q; rfl
  · intro p q r s hp hr
    subst q; subst s
    simp [structuralReplayAlgebra, receiptAlgebra, structuralCharges, hm]

def sparseStructuralCharges : AlgebraCharges Poly :=
  structuralCharges insertReceipt mulReceipt

def sparseReplayAlgebra : MarkedAlgebra (AlgebraReceipt Poly) :=
  structuralReplayAlgebra insertReceipt mulReceipt

theorem sparseReplay_interpretation :
    Interpretation sparseReplayAlgebra (receiptAlgebra sparseAlgebra sparseStructuralCharges) Eq :=
  structuralReplay_interpretation insertReceipt mulReceipt insertTerm mul
    insertReceipt_value mulReceipt_value

def replayContraction (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : AlgebraReceipt Poly :=
  contractionWith sparseReplayAlgebra s eta gamma axis m

theorem replayContraction_eq (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    replayContraction s eta gamma axis m =
      contractionReceipt sparseAlgebra sparseStructuralCharges s eta gamma axis m :=
  contractionWith_related sparseReplay_interpretation s eta gamma axis m

theorem replayContraction_value (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    (replayContraction s eta gamma axis m).value =
      product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip m)) := by
  rw [replayContraction_eq,contractionReceipt_value,contractionWith_sparse]

theorem replayContraction_calls (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    (replayContraction s eta gamma axis m).calls = contractionCalls s eta gamma axis m := by
  rw [replayContraction_eq,contractionReceipt_calls]

#print axioms sparseReplay_interpretation
#print axioms replayContraction_eq
#print axioms replayContraction_value
#print axioms replayContraction_calls
end GIR.Complexity
