import GIR.Algebra.PolynomialMass
import GIR.Counting.SchemeCounter

/-! Direct bridge from physical mass to the actual signed contraction. No
assumption of coefficient nonnegativity or uniqueness of the owner is needed
for this magnitude bound. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme

theorem schemeContract_natAbs_le (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : GIR.RobustRetrieval.Mask) :
    (schemeContract s eta gamma axis cap selection).natAbs ≤
      (((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection)).map
          coefficientMass).prod := by
  let factors := (List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color (s.incidences.zip selection)
  change (ownedSum cap axis (product s.width factors)).natAbs ≤
    (factors.map coefficientMass).prod
  exact Nat.le_trans (ownedSum_natAbs_le_mass _ _ _) (coefficientMass_product _ _)

#print axioms schemeContract_natAbs_le

end GIR.Complexity
