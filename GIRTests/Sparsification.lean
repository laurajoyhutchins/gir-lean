import GIR.Results.ExactSparsification

namespace GIRTests.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.SAT.Sparsification

/- The actual scheduled traversal, rather than a substituted leaf
counter, handles ambient free variables and zero-variable terminals. -/
#eval do
  if countWithSparsification 2 1 3 2 ([] : RawCNF 4) != some 16 then
    throw (IO.userError "empty formula lost ambient variables")
  if countWithSparsification 2 1 3 2 ([[]] : RawCNF 0) != some 0 then
    throw (IO.userError "zero-variable empty clause was not rejected")
  if countWithSparsification 2 1 3 2 ([] : RawCNF 0) != some 1 then
    throw (IO.userError "zero-variable empty formula has wrong count")
  IO.println "three actual scheduled sparsification terminal fixtures passed"

/-- Nontrivial duplicated and tautological inputs use the actual
scheduled correctness theorem; avoid evaluating huge geographic
parameters in this small regression suite. -/
example : countWithSparsification 2 1 3 2
    ([[⟨0,true⟩,⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩]] : RawCNF 3) =
    some (rawCount ([[⟨0,true⟩,⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩]] : RawCNF 3)) := by
  apply countWithSparsification_eq_some_rawCount <;> decide

end GIRTests.Sparsification
