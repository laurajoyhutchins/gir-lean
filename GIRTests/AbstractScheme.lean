import GIR.Counting.SchemeCounter
import GIR.CNF.Syntax

open GIR.Scheme

/-! Independent no-RIR specialization of the abstract engine. This direct
scheme is a tiny correctness fixture, not a subexponential construction. -/
namespace GIRTests
open GIR.Counting

def directFixture (n : Nat) (f : GIR.CNF.Formula) : Scheme (Nat × Nat × Bool) Unit where
  width := 1
  colors := 1
  variables := List.replicate n [0]
  predicates := List.replicate f.length [0]
  incidences := f.zipIdx.flatMap fun (row,r) => row.map fun (j,b) => (r,j,b)
  edge := fun i => (i.1,i.2.1)
  positive := fun i => i.2.2
  terms := fun i => [⟨i.2.1,1,[0]⟩]
  adviceConstant := fun _ _ => 0
  domains := []
  unpack := fun _ => ()
  localChecks := fun _ _ _ _ _ => true
  advice := fun _ => ()

#eval do
  let cases : List (Nat × GIR.CNF.Formula × Int) :=
    [(0,[],1),(0,[[]],0),(2,[],4),(2,[[(0,true),(1,true)]],3),
      (1,[[(0,true)],[(0,false)]],0),(2,[[(0,false)],[(1,true)]],1)]
  for (n,f,expected) in cases do
    let got := countWithScheme (directFixture n f) 0
    if got != expected then
      throw (IO.userError s!"abstract engine: {repr f}: {got} != {expected}")
  IO.println "six independent no-RIR scheme fixtures passed"

end GIRTests
