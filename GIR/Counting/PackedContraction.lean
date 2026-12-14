import GIR.Algebra.PackedInterpretation
import GIR.Counting.PolynomialInterpretation

/-! Execute the canonical marked construction with guarded integer products.
Advice enumeration, selection traversal and ownership are unchanged. -/
namespace GIR.Counting
open GIR.Algebra GIR.Algebra.PackedInteger GIR.Scheme GIR.RobustRetrieval

def schemeContractPacked (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  ownedSum cap axis (contractionWith (packedAlgebra cap axis) s eta gamma axis selection)

theorem schemeContractPacked_eq (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    schemeContractPacked s eta gamma axis cap selection =
      schemeContract s eta gamma axis cap selection := by
  have h := contractionWith_related (sparse_packed_interpretation cap axis)
    s eta gamma axis selection
  have he := ownerEq_ownedSum h
  rw [contractionWith_sparse] at he
  exact he.symm

def countWithSchemePacked (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s (List.range s.width) cap
    (fun eta gamma axis mask => schemeContractPacked s eta gamma axis cap mask)

theorem countWithSchemePacked_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemePacked s cap = countWithScheme s cap :=
  countWithContraction_congr s (List.range s.width) cap _ _
    (fun eta gamma axis mask => schemeContractPacked_eq s eta gamma axis cap mask)

#print axioms schemeContractPacked_eq
#print axioms countWithSchemePacked_eq
end GIR.Counting
