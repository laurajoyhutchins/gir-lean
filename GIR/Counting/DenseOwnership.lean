import GIR.Algebra.DenseOwnership
import GIR.Counting.OwnershipQuotient

namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- Observe only the owned entries; never reconstruct a sparse polynomial. -/
def denseOwnedSum (c a : Nat) (p : DenseOwner c a) : Int :=
  ((List.finRange (ownerSlots c a)).map fun i =>
    if owner c (ownerDecode c a i.val) == some a then p[i.val] else 0).sum

theorem denseOwnedSum_eq_observe (c a : Nat) (p : DenseOwner c a) :
    denseOwnedSum c a p = denseObserve c a (fun k => if owner c k == some a then 1 else 0) p := by
  unfold denseOwnedSum denseObserve denseTerms observe
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  split <;> simp_all

def schemeContractDense (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  denseOwnedSum cap axis (contractionWith (denseAlgebra cap axis) s eta gamma axis selection)

theorem schemeContractDense_eq (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : schemeContractDense s eta gamma axis cap selection =
    schemeContract s eta gamma axis cap selection := by
  have h := contractionWith_related (sparse_dense_interpretation cap axis) s eta gamma axis selection
  have he := h (fun k => if owner cap k == some axis then 1 else 0)
  rw [show liftWeight cap axis (fun k => if owner cap k == some axis then 1 else 0) =
    (fun e => if owner cap e == some axis then 1 else 0) from funext (liftWeight_owner cap axis),
    ← ownedSum_observe,contractionWith_sparse] at he
  rw [schemeContractDense,denseOwnedSum_eq_observe]
  exact he.symm

def countWithSchemeDense (s : Scheme I H) (cap : Nat) : Int :=
  foldChoices (fun etaFlat sum =>
    (List.range s.width).foldl (fun sum axis =>
      foldChoices (fun gammaFlat sum =>
        foldMasks (fun mask sum => sum + schemeContractDense s (s.unpack etaFlat)
          (s.unpack gammaFlat) axis cap mask) s.incidences.length cap [] sum)
        s.domains [] sum) sum) s.domains [] 0

theorem countWithSchemeDense_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeDense s cap = countWithScheme s cap := by
  simp only [countWithSchemeDense,countWithScheme,schemeContractDense_eq]

#print axioms schemeContractDense_eq
#print axioms countWithSchemeDense_eq
end GIR.Counting
