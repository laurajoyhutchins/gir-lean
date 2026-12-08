import GIR.Results.ExactSparsification

/-! Canonical executable counting interfaces and preserved refusal semantics. -/
namespace GIRTests

#check GIR.Counting.countGeographicWithParameters
#check GIR.Counting.countGeographicDirect
#check GIR.Counting.countGeographicAdmitted
#check GIR.Counting.countGeographicScheduled
#check GIR.SAT.Occurrence.countWithOccurrenceReductionParameters
#check GIR.SAT.Occurrence.countWithOccurrenceReduction
#check GIR.SAT.Sparsification.countSparsificationLeaf
#check GIR.SAT.Sparsification.countCanonicalSparsificationLeaf
#check GIR.SAT.Sparsification.countWithSparsification

example : GIR.Counting.countGeographicScheduled 0 1 2 0 [] = none := by decide
example : GIR.SAT.Occurrence.countWithOccurrenceReduction 1 3 2 0 [[(0, true)]] = none := by decide

end GIRTests
