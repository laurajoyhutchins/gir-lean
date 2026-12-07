import GIR.Complexity.AccumulatorMagnitude
import GIR.Complexity.ScheduledBudgets

/-! Instantiate the actual signed contraction and outer accumulator bounds
on both scheduled preparation branches. No arbitrary nonexistent incidence
or nonenumerated advice vector is needed. -/
namespace GIR.Complexity
open GIR.Counting GIR.Embedding GIR.RobustRetrieval

theorem direct_linear_mass (g k n : Nat) (f : Formula)
    (eta : Hints) (i : Incidence) (hi : i ∈ (directPrepared g k n f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    coefficientMass (schemeLinearPart (preparedView (directPrepared g k n f))
      eta axis remote i x) ≤ 1 := by
  obtain ⟨row,j,b,rfl⟩ := direct_incidence_origin g k n f i hi
  have h := schemeLinearPart_mass
    (preparedView (directPrepared g k n f)) eta axis remote
    ⟨(row,j),0,[],b,[⟨j,1,List.replicate (2*k) 0⟩]⟩ x
  cases remote <;>
    simpa [preparedView,directPrepared,GIR.Linear.constant,signedFold,lookup,weight] using h

theorem scheduled_enumerated_linear_mass (a b g n : Nat) (f : Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (i : Incidence) (hi : i ∈ (scheduledPrepared a b g n f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) :
    let s := preparedView (scheduledPrepared a b g n f)
    coefficientMass (schemeLinearPart s (s.unpack eta) axis remote i x) ≤
      2^(4*universalK (4*b)+1) := by
  let k := universalK (4*b)
  by_cases hd : n < paddingThreshold g k
  · have hi' : i ∈ (directPrepared g k n f).incidences := by
      simpa [scheduledPrepared,k,hd] using hi
    have hh := direct_linear_mass g k n f
      ((preparedView (directPrepared g k n f)).unpack eta) i hi' axis remote x
    have hp : 1 ≤ 2^(4*k+1) := Nat.two_pow_pos _
    simpa [scheduledPrepared,k,hd] using hh.trans hp
  · have hi' : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) (universalD a (4*b)) f).incidences := by
      simpa [scheduledPrepared,k,hd] using hi
    have he' : eta ∈ adviceVectors (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) (universalD a (4*b)) f)) := by
      simpa [scheduledPrepared,k,hd,preparedView] using he
    have hh := placed_enumerated_linear_mass g k n (universalD a (4*b)) f (by omega) hv eta he' i hi' axis remote x
    simpa [scheduledPrepared,k,hd,preparedView] using hh

theorem scheduled_countScheme_natAbs_le (a b g n : Nat) (f : Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    let cap := scheduledCap a b g n
    (countScheme s cap).natAbs ≤
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap *
        s.width * contractionMassBudget s (2^(4*universalK (4*b)+1)) := by
  let s := preparedView (scheduledPrepared a b g n f)
  let cap := scheduledCap a b g n
  apply countScheme_natAbs_le
  intro eta he gamma hgamma axis haxis mask
  apply schemeContract_mass_on_incidence
  intro x i hi remote
  exact scheduled_enumerated_linear_mass a b g n f hg hv eta he i hi axis remote x

#print axioms direct_linear_mass
#print axioms scheduled_enumerated_linear_mass
#print axioms scheduled_countScheme_natAbs_le
end GIR.Complexity
