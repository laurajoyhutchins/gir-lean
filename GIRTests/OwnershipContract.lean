import GIR.Algebra.CoefficientOwner
import GIR.Algebra.DegreeBounds
import GIR.Algebra.OwnershipPartition
import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration

open GIR.Algebra

/-! Exercise canonical ownership and degree contracts. -/
open GIR.Counting GIR.RobustRetrieval

example (cap : Nat) (e : Exponent) (hpos : 0 < e.length) (hdeg : e.sum ≤ e.length * cap) :
    ∃ axis, owner cap e = some axis ∧ axis < e.length ∧ e[axis]! ≤ cap :=
  owner_exists_of_totalDegree_le cap e hpos hdeg

example {w a cap lo : Nat} {p : Poly} (hp : DegreeBounds w a (w*cap) lo p) (hw : 0 < w) :
    ((List.range w).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  sum_ownedCoefficients_eq_atOne_of_admissibleSupport (degreeBounds_admissibleSupport hp hw)

example : boundedWeightMasks 2 1 = [[false,false],[false,true],[true,false]] := by decide
example : firstEligibleAxisFrom 1 [2,1] 0 = some 1 := by decide

#check sum_ownedSum_eq_atOne_of_admissibleSupport
#check schemeContractProduct_degreeBounds_of_valid
#check schemeContract_eq_zero_of_weight_gt_cap
#check schemeContractProduct_ownerPartition_of_valid
