import GIR.Counting.GenericExpansion
import GIR.Counting.CoefficientAlgebra

open GIR.Geography

open GIR.Algebra

/-! Compatibility specialization of the generic expansion. -/
namespace GIR.Counting
open GIR.RobustRetrieval

def clusterContributions (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) : List Poly :=
  schemeContributions (preparedView p) eta gamma axis color selected

theorem clusterSum_expansion (p : Prepared) (eta gamma : Hints)
    (axis color : Nat) (selected : List (Incidence × Bool)) :
    clusterSum p eta gamma axis color selected =
      sumPolys (clusterContributions p eta gamma axis color selected) :=
  schemeClusterSum_expansion (preparedView p) eta gamma axis color selected

theorem contract_cartesian (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : Mask) :
    let ds := (List.range p.placement.g).map fun color =>
      clusterContributions p eta gamma axis color (p.incidences.zip selection)
    contract p eta gamma axis cap selection =
      ((expandProducts (scalar (2*p.placement.k) 1) ds).map
        (ownedSum cap axis)).sum :=
  schemeContract_cartesian (preparedView p) eta gamma axis cap selection

#print axioms clusterSum_expansion
#print axioms contract_cartesian
end GIR.Counting
