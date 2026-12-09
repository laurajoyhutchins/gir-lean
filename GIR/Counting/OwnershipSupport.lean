import GIR.Algebra.OwnershipSupport
import GIR.Counting.PolynomialInterpretation

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

theorem contractionWith_ownerStorage (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    OwnerStorage cap axis (contractionWith (ownerAlgebra cap axis) s eta gamma axis selection) :=
  contractionWith_related (ownerStorage_interpretation cap axis) s eta gamma axis selection

theorem contractionWith_owner_length (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    (contractionWith (ownerAlgebra cap axis) s eta gamma axis selection).length ≤
      (cap+1)*(cap+2)^axis :=
  ownerStorage_length (contractionWith_ownerStorage s eta gamma axis cap selection)

#print axioms contractionWith_owner_length
end GIR.Counting
