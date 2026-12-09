import GIR.Algebra.OwnershipQuotient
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
  foldChoices (fun etaFlat sum =>
    (List.range s.width).foldl (fun sum axis =>
      foldChoices (fun gammaFlat sum =>
        foldMasks (fun mask sum => sum + schemeContractOwned s (s.unpack etaFlat)
          (s.unpack gammaFlat) axis cap mask) s.incidences.length cap [] sum)
        s.domains [] sum) sum) s.domains [] 0

theorem countWithSchemeOwned_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeOwned s cap = countWithScheme s cap := by
  simp only [countWithSchemeOwned,countWithScheme,schemeContractOwned_eq]

#print axioms schemeContractOwned_eq
#print axioms countWithSchemeOwned_eq
end GIR.Counting
