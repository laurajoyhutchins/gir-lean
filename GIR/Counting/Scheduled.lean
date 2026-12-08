import GIR.Counting.GeographicCount
import GIR.Geography.SchemeCorrespondence

open GIR.Algebra

/-! Compose the concrete geographic construction with the counting engine. No retrieval proof imports this module. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Geography

/-- Both branches use countPrepared. The direct branch has zero advice,
    all marker degrees zero and cap zero; it is not the test oracle. -/
def countGeographicDirect (g k n : Nat) (f : GIR.CNF.Formula) : Option Nat := do
  if !(2 ≤ g && 0 < k) || !validGraph n (f.map (List.map Prod.fst)) then none else
    let p := directPrepared g k n f
    if !supportOK p 0 then none else
      let z := countPrepared p 0
      if z < 0 then none else some z.toNat

def countGeographicScheduled (a b g n : Nat) (f : GIR.CNF.Formula) : Option Nat :=
  if !(0 < a && 2*a < b && 2 ≤ g) then none else
    let k := universalK (4*b)
    if n < paddingThreshold g k then countGeographicDirect g k n f
    else countGeographicAdmitted a b g n f

/-- Successful structural admission selects exactly this prepared object
    and cap. The sign of the result still depends on counting correctness. -/
theorem countGeographicScheduled_eq_of_admission (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    countGeographicScheduled a b g n f =
      let z := countPrepared (scheduledPrepared a b g n f) (scheduledCap a b g n)
      if z < 0 then none else some z.toNat := by
  have hk := scheduled_k_pos b (by omega)
  by_cases h : n < paddingThreshold g (universalK (4*b))
  · simp [countGeographicScheduled,scheduledPrepared,scheduledCap,countGeographicDirect,ha,hab,hg,hk,hv,h,
      direct_support]
  · have had := universal_prepared_admission a b g n f ha hab hg hv (Nat.le_of_not_gt h)
    dsimp only at had
    simp [countGeographicScheduled,scheduledPrepared,scheduledCap,countGeographicAdmitted,ha,hab,hg,hv,h,
      had.1,had.2.1,had.2.2.1,had.2.2.2]

#print axioms countGeographicScheduled_eq_of_admission

-- Deliberately only small illustrative dimensions; the actual schedule
-- uses the same uniform geographic width as the large-instance branch.
#eval do
  let cases : List (Nat × GIR.CNF.Formula × Nat) :=
    [(2,[[(0,true),(1,true)]],3),(1,[[]],0),(2,[],4),(2,[[(0,true)],[(0,false)]],0)]
  for (n,f,expected) in cases do
    if countGeographicDirect 2 1 n f != some expected then
      throw (IO.userError "countGeographicDirect differential fixture failed")
  if countGeographicDirect 2 1 1 [[(0,true),(0,false)]] != none then
    throw (IO.userError "countGeographicDirect invalid-graph refusal failed")
  IO.println "four direct counting fixtures and one invalid-graph refusal passed"

end GIR.Counting
