import GIR.Algebra.CoefficientAlgebra
import GIR.Counting.GeographicCount

open GIR.Geography

open GIR.Algebra

/-! Bridge the generic coefficient semantics to the actual geographic contract. -/
namespace GIR.Counting

theorem contract_observe (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : GIR.RobustRetrieval.Mask) :
    contract p eta gamma axis cap selection =
      observe (fun e => if owner cap e == some axis then 1 else 0)
        (product (2*p.placement.k) ((List.range p.placement.g).map fun color =>
          clusterSum p eta gamma axis color (p.incidences.zip selection))) :=
  ownedSum_observe _ _ _

#print axioms contract_observe

end GIR.Counting
