import GIR.Complexity.Composition.PolyTAssignmentCompiler

open Groundwork Groundwork.Stepped GIR.Complexity GIR.Geography GIR.Counting GIR.Algebra.OwnershipQuotient
open PolyTContractionRun PolyTPreparationRun PolyTDenseTraversal PolyTAssignmentFactors

-- Direct branch, nontrivial signs, multiple variables and an empty clause.
private def direct := directPrepared 2 1 2 [[(0,true),(1,false)],[(1,true)]]
private def emptyClause := directPrepared 2 1 1 [[]]
-- Actual occupied-copy preparation (not a supplied hint table).
private def geographic := prepare (place 2 1 2 [[0],[1]]) 0 [[(0,true)],[(1,false)]]

private def input (p : Prepared) (c a : Nat) (eta gamma : List Nat) (m : List Bool) : ContractInput :=
  (((((encodePrepared p,c),eta),a),gamma),m)

private def check (p : Prepared) (c a : Nat) (eta gamma : List Nat) (m : List Bool) : IO Unit := do
  let x := input p c a eta gamma m
  let expected := specification p c x
  let result := machine.out (machine.run x 5000)
  unless result == some expected do
    throw (IO.userError s!"contraction mismatch: {result} versus {expected}")
  let y : ColorInput := (x,(PolyTDensePair.radixWeights c a,List.replicate (cells c a) 0))
  for color in List.range p.placement.g do
    let z : ClusterInput := (y,color)
    for bits in GIR.RobustRetrieval.words (vars z).length do
      let u := assignmentStep z y.2.2 bits
      let v := assignmentResult ((z,bits),y.2.2)
      unless u == v do
        throw (IO.userError s!"assignment mismatch: {u} versus {v}")

#eval do
  check direct 0 0 [] [] [false,false,false]
  check direct 0 1 [] [] [false,false,false]
  check emptyClause 0 0 [] [] []
  let eta := List.replicate (geographic.blocks.length*geographic.keys.length) 0
  check geographic 1 0 eta eta [false,false]
  check geographic 1 1 eta eta [true,false]
  IO.println "5 native contraction/assignment differential fixtures passed"
