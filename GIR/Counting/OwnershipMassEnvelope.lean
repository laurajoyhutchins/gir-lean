import GIR.Algebra.OwnershipMassEnvelope
import GIR.Counting.PolynomialInterpretation

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def contractionPositiveMass (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : Nat :=
  contractionWith positiveMassAlgebra s eta gamma axis m

def ownerContractionMassReceipt (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) : OwnerMassReceipt :=
  contractionWith (ownerMassAlgebra cap axis) s eta gamma axis m

theorem ownerContractionMassReceipt_value (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (ownerContractionMassReceipt s eta gamma axis cap m).value = contractionWith (ownerAlgebra cap axis) s eta gamma axis m :=
  (contractionWith_related (ownerMass_value cap axis) s eta gamma axis m).symm

theorem ownerContractionMassReceipt_envelope (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    MassEnvelope (ownerContractionMassReceipt s eta gamma axis cap m) (contractionPositiveMass s eta gamma axis m) :=
  contractionWith_related (ownerMass_envelope cap axis) s eta gamma axis m

theorem ownerContractionMassReceipt_width (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask)
    (B : Nat) (h : contractionPositiveMass s eta gamma axis m < 2^B) :
    (ownerContractionMassReceipt s eta gamma axis cap m).peak < 2^B :=
  Nat.lt_of_le_of_lt (ownerContractionMassReceipt_envelope s eta gamma axis cap m).2.1 h

/-- The same positive envelope bounds the reference sparse construction. -/
theorem sparseContraction_peak_envelope (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (m : Mask) :
    PeakEnvelope coefficientMass
      (contractionWith (peakMassAlgebra sparseAlgebra coefficientMass) s eta gamma axis m)
      (contractionPositiveMass s eta gamma axis m) :=
  contractionWith_related (peakMass_envelope _ _ sparse_mass_interpretation) s eta gamma axis m

#print axioms sparseContraction_peak_envelope
#print axioms ownerContractionMassReceipt_value
#print axioms ownerContractionMassReceipt_envelope
#print axioms ownerContractionMassReceipt_width
end GIR.Counting
