import GIR

/-! Smoke test the public import surface, not the filesystem replay order. -/
namespace GIRTests
open GIR.Counting

#check common_reference_owner_recovery
#check schemeValid_contract_owner_partition
#check schemeContract_highWeight_zero
#check schemeContract_foldMasks_full
#check degreeWindow_sumPolys

example : DegreeWindow 2 0 2 1 (sumPolys [[([1,1],-2)],[([1,1],2)]]) := by
  apply degreeWindow_sumPolys
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> simp [DegreeWindow,Supported]

example : DegreeWindow 2 0 0 5 (sumPolys []) :=
  degreeWindow_sumPolys [] (by simp)

end GIRTests
