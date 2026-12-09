import GIR.Algebra.ResourceInterpretation
import GIR.Algebra.CoefficientScatter
import GIR.Algebra.OwnershipSupport
import GIR.Counting.PolynomialInterpretation

/-! Shared algebra-level resource receipts. Enumeration and physical bit
costs are deliberately outside this interface. -/
namespace GIR.Counting
open GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Scheme GIR.RobustRetrieval

def contractionCalls (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : AlgebraCalls :=
  contractionWith callAlgebra s eta gamma axis m

def contractionReceipt (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : AlgebraReceipt A :=
  contractionWith (receiptAlgebra a c) s eta gamma axis m

theorem contractionReceipt_value (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    (contractionReceipt a c s eta gamma axis m).value = contractionWith a s eta gamma axis m :=
  (contractionWith_related (receipt_value_interpretation a c) s eta gamma axis m).symm

theorem contractionReceipt_calls (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    (contractionReceipt a c s eta gamma axis m).calls = contractionCalls s eta gamma axis m :=
  contractionWith_related (receipt_calls_interpretation a c) s eta gamma axis m

theorem contractionReceipt_size (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    c.size (contractionWith a s eta gamma axis m) ≤
      (contractionReceipt a c s eta gamma axis m).largestValue := by
  rw [← contractionReceipt_value a c s eta gamma axis m]
  exact contractionWith_related (receipt_size_interpretation a c) s eta gamma axis m

theorem contractionReceipt_charge_le (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (B : Nat) (h : ChargesBounded c B) (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    (contractionReceipt a c s eta gamma axis m).charge ≤ B*(contractionCalls s eta gamma axis m).total := by
  have hb := contractionWith_related (bounded_charge_interpretation a c B h) s eta gamma axis m
  change (contractionReceipt a c s eta gamma axis m).charge ≤ B*(contractionReceipt a c s eta gamma axis m).calls.total at hb
  rwa [contractionReceipt_calls] at hb

/-- Coefficient magnitude summary with no sparse polynomial construction. -/
def contractionMassSummary (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : Nat :=
  contractionWith massAlgebra s eta gamma axis m

theorem contractionMassSummary_sound (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    coefficientMass (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip m))) ≤
      contractionMassSummary s eta gamma axis m := by
  rw [← contractionWith_sparse]
  exact contractionWith_related sparse_mass_interpretation s eta gamma axis m

theorem schemeContract_natAbs_le_summary (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (schemeContract s eta gamma axis cap m).natAbs ≤ contractionMassSummary s eta gamma axis m :=
  Nat.le_trans (ownedSum_natAbs_le_mass _ _ _) (contractionMassSummary_sound s eta gamma axis m)

/-- Measure the candidate pairs of the current dense multiplication. Each
multiplication has two nested traversals of the same fixed index domain,
including zero coefficients. This does not charge any other operation. -/
def densePairCharges (c a : Nat) : AlgebraCharges (Array Int) :=
  mulOnlyCharges (fun _ => ownerSlots c a) ((ownerSlots c a)^2)

theorem densePairReceipt_charge (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (contractionReceipt (denseArrayAlgebra cap axis) (densePairCharges cap axis) s eta gamma axis m).charge =
      (ownerSlots cap axis)^2 * (contractionCalls s eta gamma axis m).muls := by
  have h := contractionWith_related (mul_only_interpretation (denseArrayAlgebra cap axis)
    (fun _ => ownerSlots cap axis) ((ownerSlots cap axis)^2)) s eta gamma axis m
  change (contractionReceipt (denseArrayAlgebra cap axis) (densePairCharges cap axis) s eta gamma axis m).charge =
    (ownerSlots cap axis)^2 * (contractionReceipt (denseArrayAlgebra cap axis) (densePairCharges cap axis) s eta gamma axis m).calls.muls at h
  rwa [contractionReceipt_calls] at h

#print axioms contractionReceipt_value
#print axioms contractionReceipt_calls
#print axioms contractionReceipt_charge_le
#print axioms contractionMassSummary_sound
#print axioms schemeContract_natAbs_le_summary
#print axioms densePairReceipt_charge
end GIR.Counting
