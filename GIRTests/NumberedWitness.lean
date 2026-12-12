import GIR.Complexity.Composition.NumberedWitnessNat
import GIR.Complexity.Composition.ConstructiveHost

namespace GIRTests.NumberedWitness
open Groundwork Groundwork.TM NumberedPolyTWitness

private def reverseW : NumberedPolyTWitness (fun w : List Bool => w.reverse) :=
  reverse id'

private def additionW : NumberedPolyTWitness (fun p : Nat × Nat => p.1+p.2) :=
  add (fst id') (snd id')

-- Force executable label codes through fold, list and binary arithmetic.
#eval reverseW.labels.count
#eval additionW.labels.count

example : PolyT (fun p : Nat × Nat => p.1+p.2) := additionW.witness.toPolyT
end GIRTests.NumberedWitness
