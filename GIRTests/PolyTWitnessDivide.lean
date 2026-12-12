import GIRTests.PolyTWitness

namespace GIRTests.PolyTWitness
open Groundwork Groundwork.TM Turing

def divWitness : PolyTWitness (fun p : Nat × Nat => p.1 / p.2) :=
  PolyTWitness.div (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd PolyTWitness.id')

#eval profileReplay "div(7,2)" (fun _ => divWitness.fragment) (wd ((7, 2) : Nat × Nat)) (wd (3 : Nat)) 10000000

end GIRTests.PolyTWitness
