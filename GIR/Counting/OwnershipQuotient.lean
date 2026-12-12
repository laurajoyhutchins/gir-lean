import GIR.Algebra.OwnershipInterpretation
import GIR.Counting.PolynomialInterpretation

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- Execute the existing contraction over bounded ownership keys, observing
only at the end. Advice and selection traversal are unchanged. -/
def schemeContractOwned (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  ownedSum cap axis (contractionWith (ownerAlgebra cap axis) s eta gamma axis selection)

theorem schemeContractOwned_eq (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    schemeContractOwned s eta gamma axis cap selection =
      schemeContract s eta gamma axis cap selection := by
  have h := contractionWith_related (sparse_owner_interpretation cap axis)
    s eta gamma axis selection
  have he := ownerEq_ownedSum h
  rw [contractionWith_sparse] at he
  exact he.symm

/-- Preserve all three streamed enumeration loops. -/
def countWithSchemeOwned (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s (List.range s.width) cap
    (fun eta gamma axis mask => schemeContractOwned s eta gamma axis cap mask)

theorem countWithSchemeOwned_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeOwned s cap = countWithScheme s cap := by
  exact countWithContraction_congr s (List.range s.width) cap _ _
    (fun eta gamma axis mask => schemeContractOwned_eq s eta gamma axis cap mask)

#print axioms schemeContractOwned_eq
#print axioms countWithSchemeOwned_eq
end GIR.Counting
