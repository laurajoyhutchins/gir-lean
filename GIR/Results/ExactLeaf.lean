import GIR.Counting.ModelCountEquality
import GIR.Geography.Certification
import GIR.Counting.Scheduled
import GIR.Results.ScheduledOccurrence

/-! Compose the native scheme certificate and generic exact-count theorem
with the actual scheduled executable, covering both preparation branches.
No reference enumerator is invoked by the executable. -/
namespace GIR.Counting
open GIR.Geography

theorem modelCount_eq_oracle (n : Nat) (f : GIR.CNF.Formula) :
    GIR.CNF.modelCount n f = oracle n f := rfl

/-- On valid parameter and admitted graph inputs, the actual scheduled
counter returns the exact finite model count, without refusal. -/
theorem countGeographicScheduled_eq_some_oracle (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    countGeographicScheduled a b g n f = some (oracle n f) := by
  have hs := scheduled_scheme_valid a b g n f ha hab hg hv
  have he := countWithScheme_eq_modelCount _ n (scheduledCap a b g n) f hs
  have hz : countPrepared (scheduledPrepared a b g n f) (scheduledCap a b g n) =
      (oracle n f : Int) := by
    simpa only [countPrepared, modelCount_eq_oracle] using he
  rw [countGeographicScheduled_eq_of_admission a b g n f ha hab hg hv]
  simp [hz]

#print axioms modelCount_eq_oracle
#print axioms countGeographicScheduled_eq_some_oracle
end GIR.Counting

namespace GIR.SAT.Occurrence
open GIR.Counting

/-- Occurrence reduction and free-variable multiplicity are native
theorems, not premises of this end-to-end bounded-width count. -/
theorem countWithOccurrenceReduction_eq_some_oracle (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validInput n f = true) :
    countWithOccurrenceReduction a b g n f = some (oracle n f) :=
  countWithOccurrenceReduction_eq_some_oracle_of_graphCount a b g n f hv
    (fun m q hq => countGeographicScheduled_eq_some_oracle a b g m q ha hab hg hq)

#print axioms countWithOccurrenceReduction_eq_some_oracle
end GIR.SAT.Occurrence
