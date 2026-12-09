import GIR

open GIR.Algebra

/-! Smoke test the public import surface, not the filesystem replay order. -/
namespace GIRTests
open GIR.Counting

#check sum_ownedSum_eq_atOne_of_admissibleSupport
#check schemeContractProduct_ownerPartition_of_valid
#check schemeContract_eq_zero_of_weight_gt_cap
#check foldMasks_schemeContract_eq_fullSum
#check degreeBounds_sumPolys

example : DegreeBounds 2 0 2 1 (sumPolys [[([1,1],-2)],[([1,1],2)]]) := by
  apply degreeBounds_sumPolys
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> simp [DegreeBounds,StoredExponentsSatisfy]

example : DegreeBounds 2 0 0 5 (sumPolys []) :=
  degreeBounds_sumPolys [] (by simp)

end GIRTests
