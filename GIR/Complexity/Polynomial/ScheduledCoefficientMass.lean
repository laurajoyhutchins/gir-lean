import GIR.Complexity.Polynomial.ContractionCoefficientMass
import GIR.Complexity.Geography.EnumeratedAdviceBounds

/-! Stronger scheduled physical mass envelope. In contrast to a bound on
the signed result, this controls the term contributions to both magnitude
buckets, including cancellation. The outer two-bucket fold still has to
consume this bound on every enumerated contraction. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

theorem scheduled_contract_polynomial_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (axis : Nat) (selection : Mask) :
    let s := preparedView (scheduledPrepared a b g n f)
    coefficientMass (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color
        (s.incidences.zip selection))) ≤
      contractionMassBudget s (2^(3*universalK (4*b)+1)) := by
  apply schemeContract_polynomial_mass_on_incidence
  intro x i hi remote
  exact scheduled_enumerated_linear_mass a b g n f hg hv eta he i hi axis remote x

#print axioms scheduled_contract_polynomial_mass
end GIR.Complexity
