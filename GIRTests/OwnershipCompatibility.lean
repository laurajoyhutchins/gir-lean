import GIR.Algebra.Ownership
import GIR.Algebra.DegreeSupport
import GIR.Algebra.OwnershipRecovery
import GIR.Counting.FactorDegree
import GIR.Counting.ContractionDegree
import GIR.Counting.SelectionDegree
import GIR.Counting.ContractOwnership
import GIR.Counting.MaskEnumeration

/-! Temporary compatibility names retain the old types and import paths
    while active milestone branches migrate to canonical names. -/
open GIR.Counting GIR.RobustRetrieval

example (cap : Nat) (e : Exponent) (hpos : 0 < e.length) (hdeg : e.sum ≤ e.length * cap) :
    ∃ axis, owner cap e = some axis ∧ axis < e.length ∧ e[axis]! ≤ cap :=
  owner_exists cap e hpos hdeg

example {w a cap lo : Nat} {p : Poly} (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w) :
    ((List.range w).map fun i => ((p.filter (fun (e,_) => owner cap e == some i)).map Prod.snd).sum).sum = atOne p :=
  degreeWindow_owner_filter_sum hp hw

example : lowMasks 2 1 = boundedWeightMasks 2 1 := rfl
example : firstLow 1 [2,1] 0 = firstEligibleAxisFrom 1 [2,1] 0 := rfl

#check common_reference_owner_recovery
#check schemeValid_contract_degreeWindow
#check schemeContract_highWeight_zero
#check schemeValid_contract_owner_partition
