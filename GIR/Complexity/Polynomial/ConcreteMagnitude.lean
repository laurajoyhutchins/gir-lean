import GIR.Complexity.Polynomial.AccumulatorPrefixBounds
import GIR.Complexity.Parameters.ScheduledBudgets

/-! Instantiate the actual signed contraction and outer accumulator bounds
on both scheduled preparation branches. No arbitrary nonexistent incidence
or nonenumerated advice vector is needed. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

theorem scheduled_countScheme_natAbs_le (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    let cap := scheduledCap a b g n
    (countWithScheme s cap).natAbs ≤
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap *
        s.width * contractionMassBudget s (2^(4*universalK (4*b)+1)) := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  apply countScheme_natAbs_le
  intro eta he gamma hgamma axis haxis mask
  apply schemeContract_mass_on_incidence
  intro x i hi remote
  exact scheduled_enumerated_linear_mass a b g n f hg hv eta he i hi axis remote x

#print axioms scheduled_countScheme_natAbs_le
end GIR.Complexity
