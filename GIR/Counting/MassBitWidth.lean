import GIR.Algebra.MassBitWidth
import GIR.Counting.OwnershipMassEnvelope

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def contractionMassWidth (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) : Nat :=
  contractionWith massWidthAlgebra s eta gamma axis m

theorem contractionMassWidth_sound (s : Scheme I H) (eta gamma : H) (axis : Nat) (m : Mask) :
    contractionPositiveMass s eta gamma axis m < 2^contractionMassWidth s eta gamma axis m :=
  contractionWith_related positiveMass_width_interpretation s eta gamma axis m

theorem ownerContraction_peak_width (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (ownerContractionMassReceipt s eta gamma axis cap m).peak < 2^contractionMassWidth s eta gamma axis m :=
  ownerContractionMassReceipt_width s eta gamma axis cap m _ (contractionMassWidth_sound s eta gamma axis m)

#print axioms contractionMassWidth_sound
#print axioms ownerContraction_peak_width
end GIR.Counting
