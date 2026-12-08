import GIR.Counting.ModelCountEquality
import GIR.Geography.Certification
import GIR.Counting.Scheduled
import GIR.Results.ScheduledOccurrence

/-! Compose the native scheme certificate and generic exact-count theorem
with the actual scheduled executable, covering both preparation branches.
No reference enumerator is invoked by the executable. -/
namespace GIR.Counting
open GIR.Embedding

theorem modelCount_eq_oracle (n : Nat) (f : GIR.CNF.Formula) :
    GIR.CNF.modelCount n f = oracle n f := rfl

/-- On valid parameter and admitted graph inputs, the actual scheduled
counter returns the exact finite model count, without refusal. -/
theorem scheduledRun_exact (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    scheduledRun a b g n f = some (oracle n f) := by
  have hs := scheduled_scheme_valid a b g n f ha hab hg hv
  have he := countWithScheme_eq_modelCount _ n (scheduledCap a b g n) f hs
  have hz : countPrepared (scheduledPrepared a b g n f) (scheduledCap a b g n) =
      (oracle n f : Int) := by
    simpa only [countPrepared, modelCount_eq_oracle] using he
  rw [scheduled_run_eq a b g n f ha hab hg hv]
  simp [hz]

#print axioms modelCount_eq_oracle
#print axioms scheduledRun_exact
end GIR.Counting

namespace GIR.Reduction
open GIR.Counting

/-- Occurrence reduction and free-variable multiplicity are native
theorems, not premises of this end-to-end bounded-width count. -/
theorem scheduledOccurrenceRun_exact (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validInput n f = true) :
    scheduledOccurrenceRun a b g n f = some (oracle n f) :=
  scheduledOccurrenceRun_complete_of_graph a b g n f hv
    (fun m q hq => scheduledRun_exact a b g m q ha hab hg hq)

#print axioms scheduledOccurrenceRun_exact
end GIR.Reduction
