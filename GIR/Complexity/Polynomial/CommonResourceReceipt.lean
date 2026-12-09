import GIR.Complexity.Polynomial.OperationReceiptCore
import GIR.Counting.ResourceInterpretation

/-! Bridge #8's structural list receipts to the shared contraction. Only
insertion visits and fold transitions (plus explicitly labeled negation
visits) are charged. This is not a finite-alphabet execution theorem. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

def sparseStructuralCharges : AlgebraCharges Poly :=
  ⟨0, fun w z => (insertReceipt (List.replicate w 0) z []).2,
    fun e z p => (insertReceipt e z p).2,
    fun p q => (addReceipt p q).2, List.length,
    fun p q => (mulReceipt p q).2, List.length⟩

/-- Execute each primitive receipt once and use its actual output, instead
of independently constructing the value and replaying it for the charge. -/
def sparseReplayAlgebra : MarkedAlgebra (AlgebraReceipt Poly) :=
  ⟨AlgebraReceipt.leaf List.length [] {zeros := 1} 0,
    fun w z =>
      let r := insertReceipt (List.replicate w 0) z []
      AlgebraReceipt.leaf List.length r.1 {constants := 1} r.2,
    fun e z p =>
      let r := insertReceipt e z p.value
      AlgebraReceipt.unary List.length p r.1 {inserts := 1} r.2,
    fun p q =>
      let r := addReceipt p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {adds := 1} r.2,
    fun p => AlgebraReceipt.unary List.length p (neg p.value) {negs := 1} p.value.length,
    fun p q =>
      let r := mulReceipt p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {muls := 1} r.2⟩

theorem sparseReplay_interpretation :
    Interpretation sparseReplayAlgebra (receiptAlgebra sparseAlgebra sparseStructuralCharges) Eq := by
  constructor
  · rfl
  · intro w z
    simp [sparseReplayAlgebra,receiptAlgebra,sparseStructuralCharges,sparseAlgebra,scalar,insertReceipt_value]
  · intro e z p q h
    subst q
    simp [sparseReplayAlgebra,receiptAlgebra,sparseStructuralCharges,sparseAlgebra,insertReceipt_value]
  · intro p q r s hp hr
    subst q; subst s
    simp [sparseReplayAlgebra,receiptAlgebra,sparseStructuralCharges,sparseAlgebra,addReceipt_value]
  · intro p q h; subst q; rfl
  · intro p q r s hp hr
    subst q; subst s
    simp [sparseReplayAlgebra,receiptAlgebra,sparseStructuralCharges,sparseAlgebra,mulReceipt_value]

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
