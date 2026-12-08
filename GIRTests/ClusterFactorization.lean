import GIR.Counting.GlobalMarkedExpansion
import GIR.Counting.AdviceElimination

open GIR.Scheme

open GIR.Algebra

/-! Differential fixtures on the actual Lean executable, with nontrivial
advice fibres, two axes, mixed marker vectors and an empty color. -/
namespace GIRTests.ClusterFactorization
open GIR.Counting GIR.RobustRetrieval
open GIR.Counting.MarkedExpansion GIR.Counting.ClusterEnumeration

private def bit (b : Bool) : Int := if b then 1 else 0

/-- All predicate addresses are [0,0]. Variable 1 has address [1,1],
variable 2 has [1,0]. The extra terms for variable 1 have different
markers and cancel only at evaluation at one with genuine advice.
The third color is empty on both axes. -/
def fixture (f : GIR.CNF.Formula) : Scheme (Nat × Nat × Bool) (List Int) where
  width := 2
  colors := 3
  variables := [[0,0],[1,1],[1,0]]
  predicates := List.replicate f.length [0,0]
  incidences := (f.zipIdx.flatMap fun (row,r) => row.map fun (j,b) => (r,j,b)).reverse
  edge := fun i => (i.1,i.2.1)
  positive := fun i => i.2.2
  terms := fun i =>
    if i.2.1 == 1 then
      [⟨1,1,[1,1]⟩,⟨2,3,[1,0]⟩,⟨2,-1,[1,0]⟩,⟨0,-1,[0,0]⟩]
    else [⟨i.2.1,1,if i.2.1 == 0 then [0,0] else [1,0]⟩]
  adviceConstant := fun eta i => if i.2.1 == 1 then eta[0]! - 2*eta[2]! else 0
  domains := List.replicate 3 [0,1]
  unpack := id
  advice := fun x => (List.range 3).map (fun j => bit (x j))
  localChecks := fun eta gamma a c x =>
    eta == gamma && (List.range 3).all (fun j =>
      if ([[0,0],[1,1],[1,0]] : List (List Nat))[j]![a]! == c
      then eta[j]! == bit (x j) else true)

private def checkPoly (label : String) (p q : Poly) : IO Unit := do
  for e in p.map Prod.fst ++ q.map Prod.fst do
    if coeff p e != coeff q e then
      throw (IO.userError s!"{label}: coefficient {repr e}: {coeff p e} != {coeff q e}")

/-- Direct truth table, independent of the marked polynomial, advice and
cluster enumeration. Bits are accessed directly rather than via readBits. -/
private def brute (f : GIR.CNF.Formula) : Int :=
  ((words 3).filter fun w => f.all fun row =>
    row.any fun (j,b) => w[j]! == b).length

#eval do
  let one := fixture [[(1,true)]]
  let x : Nat → Bool := fun _ => true
  let eta := one.advice x
  -- Hand-derived nonzero coefficient table for x = 111:
  -- -2 + 2 t_0 + t_0 t_1. No polynomial construction in this oracle.
  let expected : Poly := [([0,0],-2),([1,0],2),([1,1],1)]
  for a in List.range one.width do
    let ref := schemeMarkedReference one eta a x
    checkPoly "hand-derived reference" ref expected
    let actual := sumPolys ((words one.incidences.length).map fun m =>
      globalUnchecked one eta a m x)
    checkPoly "actual unchecked expansion" actual expected
  let cases : List GIR.CNF.Formula :=
    [[],[[]],[[(1,true)]],[[(1,false)]],
     [[(1,true),(2,false),(1,true)],[(0,true),(1,false)]],
     [[(1,true),(1,false)]], [[(2,true)],[(2,false)]]]
  for f in cases do
    let s := fixture f
    let cap := s.incidences.length
    if countWithScheme s cap != brute f then
      throw (IO.userError s!"streamed counter: {repr f}: {countWithScheme s cap} != {brute f}")
    for w in words 3 do
      let x := wordAssignment s w
      let eta := s.advice x
      let ref := schemeMarkedReference s eta 0 x
      for a in List.range s.width do
        checkPoly "axis-independent reference" (schemeMarkedReference s eta a x) ref
        checkPoly "full selected expansion"
          (sumPolys ((words s.incidences.length).map fun m => globalUnchecked s eta a m x)) ref
        for m in words s.incidences.length do
          let genuine := globalUnchecked s eta a m x
          let checked := globalChecked s eta eta a m x
          checkPoly "genuine fibre" checked genuine
          if !(globalChecked s eta [] a m x).isEmpty then
            throw (IO.userError "incorrect split advice was not rejected")
  IO.println "cluster factorization fixtures passed (mixed markers, signed cancellation, advice fibres, repeated occurrences, empty rows/colors)"

end GIRTests.ClusterFactorization
