import GIR.Complexity.Composition.NumberedContractFrontend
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
open GIR.Complexity.ContractInput GIR.Complexity.ContractAnswer GIR.Complexity.RawCounter

example : PolyT parse := parse_numbered.witness.toPolyT
example : PolyT narrow := narrow_numbered.witness.toPolyT
example : PolyT answer := answer_numbered.witness.toPolyT
#eval answer_numbered.labels.count

end GIRTests.NumberedWitness
