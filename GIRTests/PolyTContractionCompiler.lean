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
