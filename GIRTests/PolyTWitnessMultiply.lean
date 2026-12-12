import GIRTests.PolyTWitness

namespace GIRTests.PolyTWitness
open Groundwork Groundwork.TM Turing

def mulWitness : PolyTWitness (fun p : Nat × Nat => p.1 * p.2) :=
  PolyTWitness.mul (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd PolyTWitness.id')

#eval profileReplay "mul(2,3)" (fun _ => mulWitness.fragment) (wd ((2, 3) : Nat × Nat)) (wd (6 : Nat)) 10000000

end GIRTests.PolyTWitness
