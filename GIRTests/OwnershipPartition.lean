import GIR.Counting.DegreeAccounting

open GIR.Algebra

namespace GIRTests
open GIR.Counting

-- Exact signed recovery, including repeated exponent keys and multi-owner candidates.
private def signedPoly : Poly := [([0,1],-3),([2,0],5),([0,1],2),([1,1],-7)]
example : atOne signedPoly = -3 := by decide
example : ((List.range 2).map fun i =>
    ((signedPoly.filter fun (e,_) => owner 1 e == some i).map Prod.snd).sum) = [-8,5] := by decide
example : DegreeBounds 2 0 2 0 signedPoly := by
  intro t ht
  simp [signedPoly] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide
example : ((List.range 2).map fun i =>
    ((signedPoly.filter fun (e,_) => owner 1 e == some i).map Prod.snd).sum).sum = atOne signedPoly := by
  apply sum_ownedCoefficients_eq_atOne_of_admissibleSupport
  intro t ht
  simp [signedPoly] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact ⟨by decide, by decide, 0, by decide, by decide, by decide⟩ | exact ⟨by decide, by decide, 1, by decide, by decide, by decide⟩

-- A budget violation is not silently claimed to be covered by the theorem.
example : owner 1 [2,2] = none := by decide
example : atOne ([] : Poly) = 0 := by decide
end GIRTests
