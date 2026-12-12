import GIR.Algebra.OwnershipPartition

/-! Standalone algebra fixtures. No retrieval, scheme or counting imports. -/
namespace GIRTests.Algebra
open GIR.Algebra

example : (insertTerm [1, 0] (-2) [([1, 0], 2)] : Poly) = [] := by decide
example : mul [([1, 0], -3)] [([0, 1], 2)] = [([1, 1], -6)] := by decide
example : atOne (add [([1], -2)] [([1], 2)]) = 0 := by decide
example : owner 1 [2, 1, 0] = some 1 := by decide
example : owner 0 [1, 1] = none := by decide
example : ownedSum 1 0 [([1, 0], -3), ([2, 0], 5)] = -3 := by decide

#check GIR.Algebra.PolyEq
#check GIR.Algebra.degreeBounds_product_map
#check GIR.Algebra.sum_ownedSum_eq_atOne_of_admissibleSupport

end GIRTests.Algebra
