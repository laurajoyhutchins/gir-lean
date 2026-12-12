import GIRTests.PolyTWitness

namespace GIRTests.PolyTWitness
open Groundwork Groundwork.TM Turing

def signedWitness : PolyTWitness (fun p : Int × Int => p.1 + p.2) :=
  PolyTWitness.addZ (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd PolyTWitness.id')

#eval profileReplay "signed(-3,2)" (fun _ => signedWitness.fragment) (wd ((-3, 2) : Int × Int)) (wd (-1 : Int)) 10000000

end GIRTests.PolyTWitness
