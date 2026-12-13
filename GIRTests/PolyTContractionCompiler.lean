import GIR.Complexity.Composition.PolyTContractionCompiler
import GIR.Complexity.Composition.PolyTDenseTraversalCompiler
import GIR.Complexity.Polynomial.PolyTDenseProduct
import GIR.Complexity.Composition.PolyTContractionAllocation

open Groundwork Groundwork.Stepped GIR.Complexity
open PolyTContractionRun

/-- The pending assignment transition is the only compiler premise of
 the actual prepared-data counter. Its uniform run bound is separate. -/
@[instance_reducible] noncomputable def preparedCounterCompiler
    (h : PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)) :
    IsPolyT (PolyTDenseTraversal.body machine) := by
  letI := machinePoly h
  exact PolyTDenseTraversal.bodyIsPolyT machine

open PolyTDenseProduct in
example : product (1, [], [1,0], [[2,3],[4,-2]]) = [8,8] := by decide
open PolyTDenseProduct in
example : product (1, [], [3,-7], []) = [3,-7] := by decide
open PolyTDenseProduct in
example : product (1, [], [0,3], [[0,-2]]) = [0,0] := by decide
open PolyTDenseProduct in
example : product (1, [], [2,3], [[]]) = [0,0] := by decide

#print axioms preparedCounterCompiler

open GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Counting GIR.Scheme GIR.RobustRetrieval

private def fixture : Scheme Nat Unit where
  width := 2
  colors := 2
  «variables» := [[0,1],[1,0]]
  predicates := [[0,0]]
  incidences := [0,1]
  edge i := (0,i)
  positive i := i == 0
  terms i := [⟨i,2,[0,0]⟩,⟨i,-1,[0,0]⟩,⟨i,3,[1,0]⟩,⟨i,-2,[0,2]⟩]
  adviceConstant _ i := if i == 0 then -1 else 1
  domains := []
  unpack _ := ()
  localChecks _ _ _ _ _ := true
  advice _ := ()

-- Exercise the actual radix-based compiler algebra, not an array surrogate.
#eval do
  for axis in List.range 2 do
    for cap in List.range 3 do
      for mask in GIR.RobustRetrieval.words 2 do
        let xs := contractionWith
          (PolyTContractionTable.algebra cap axis (PolyTDensePair.radixWeights cap axis)
            (List.replicate (cells cap axis) 0)) fixture () () axis mask
        unless (xs.drop (xs.length-(cap+1))).sum == schemeContract fixture () () axis cap mask do
          throw (IO.userError "list contraction differential fixture failed")
  IO.println "24 direct list contraction differential fixtures passed"

example : PolyTDenseConvolution.convolution (0,[],[7],[-3]) = [-21] := by decide
example : ([([3,2,0],7),([9,2,100],-7),([3,3],19)] : Poly).foldl
    (fun xs t => PolyTContractionTable.insert 2 1 (PolyTDensePair.radixWeights 2 1) t.1 t.2 xs)
    (List.replicate 12 0) = List.replicate 12 0 := by decide
