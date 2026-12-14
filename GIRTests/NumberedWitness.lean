import GIR.Complexity.Composition.NumberedMachine
import GIR.Complexity.Composition.ConstructiveHost

namespace GIRTests.NumberedWitness
open Groundwork Groundwork.TM NumberedPolyTWitness

private def reverseW : NumberedPolyTWitness (fun w : List Bool => w.reverse) :=
  reverse id'

private def directedW : NumberedPolyTWitness
    (fun p : Nat × List Nat => p.2.map (fun q => q+p.1)) := by numbered_fun

#eval directedW.labels.count

-- Imported certificates are reused as data, rather than unfolded to
-- reconstruct their machines. Check the migrated declarations against
-- the exact previous compositions, including their label codes.
section DiscoveredComposition
open GIR.Complexity.PolyTAssignmentFactors GIR.Complexity.PolyTContractionRun
open GIR.Complexity.PolyTContractionTable GIR.Complexity.PolyTIncidenceProduction
open GIR.Complexity.PolyTOccupiedCopies

private def discoveredEta : NumberedPolyTWitness etaData := by numbered_fun

example : discoveredEta = etaData_numbered := rfl

set_option maxHeartbeats 8000000 in
example : etaData_numbered =
    NumberedPolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.1.1.2))
      unpackData_numbered (NumberedPolyTWitness.prodMk data_numbered
        NumberedPolyTWitness.id'.fst.fst.fst.snd) := rfl

set_option maxHeartbeats 8000000 in
example : gammaData_numbered =
    NumberedPolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.2))
      unpackData_numbered (NumberedPolyTWitness.prodMk data_numbered
        NumberedPolyTWitness.id'.fst.snd) := rfl

private def localComposition (f : Nat → Nat) (w : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun p : Nat × Bool => f p.1) := by numbered_fun

example (f : Nat → Nat) (w : NumberedPolyTWitness f) :
    localComposition f w = NumberedPolyTWitness.comp w NumberedPolyTWitness.id'.fst := rfl

-- No registration attributes or naming conventions: both definitions
-- are discovered from their elaborated types.
namespace AutoDiscovery

def probe (n : Nat) : Nat := n

def arbitraryCertificate : NumberedPolyTWitness probe := id'

def aliasCertificate : NumberedPolyTWitness probe := arbitraryCertificate

private def automatic : NumberedPolyTWitness probe := by numbered_fun
example : automatic = arbitraryCertificate := rfl

-- The specification is unchanged but the fragment composition is not.
def alternativeCertificate : NumberedPolyTWitness probe :=
  NumberedPolyTWitness.comp NumberedPolyTWitness.id' NumberedPolyTWitness.id'

example : NumberedPolyTWitness probe := by
  fail_if_success numbered_fun
  exact arbitraryCertificate

example (w : NumberedPolyTWitness probe) :
    NumberedPolyTWitness probe := by numbered_fun

-- Generic definitions are indexed by the certificate's result type.
-- Retain a composition rather than the identity fragment, so these
-- equalities detect accidental fallback to unfolding the function.
def genericProbe {α : Type} (x : α) : α := x

def genericCertificate {α : Type} [Enc α] :
    NumberedPolyTWitness (@genericProbe α) :=
  NumberedPolyTWitness.comp NumberedPolyTWitness.id' NumberedPolyTWitness.id'

private def genericNat : NumberedPolyTWitness (@genericProbe Nat) := by numbered_fun
private def genericBool : NumberedPolyTWitness (@genericProbe Bool) := by numbered_fun
private def genericType {α : Type} [Enc α] :
    NumberedPolyTWitness (@genericProbe α) := by numbered_fun

example : genericNat = genericCertificate := rfl
example : genericBool = genericCertificate := rfl
example {α : Type} [Enc α] : @genericType α _ = genericCertificate := rfl

private def genericNested :
    NumberedPolyTWitness (fun p : Nat × Bool => genericProbe (genericProbe p.1)) := by
  numbered_fun

example : genericNested =
    NumberedPolyTWitness.comp genericCertificate
      (NumberedPolyTWitness.comp genericCertificate NumberedPolyTWitness.id'.fst) := rfl

def parameterProbe (n x : Nat) : Nat := x + n

def parameterCertificate (n : Nat) : NumberedPolyTWitness (parameterProbe n) :=
  NumberedPolyTWitness.add NumberedPolyTWitness.id' (NumberedPolyTWitness.const n)

private def parameterWitness (n : Nat) : NumberedPolyTWitness (parameterProbe n) := by
  numbered_fun

example (n : Nat) : parameterWitness n = parameterCertificate n := rfl

-- Unrelated ordinary arguments are not guessed.
def unresolvedProbe (n : Nat) : Nat := n

def unresolvedCertificate (_n : Nat) : NumberedPolyTWitness unresolvedProbe :=
  NumberedPolyTWitness.comp NumberedPolyTWitness.id' NumberedPolyTWitness.id'

private def unresolvedFallback : NumberedPolyTWitness unresolvedProbe := by numbered_fun
example : unresolvedFallback = NumberedPolyTWitness.id' := rfl

end AutoDiscovery

end DiscoveredComposition

-- Exercise the actual constant behind the exported decide alias, its
-- unfolded recursor, and a Boolean conditional on a decidable predicate.
private def decisionW : NumberedPolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  numbered_fun

private def unfoldedDecisionW : NumberedPolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  unfold Decidable.decide
  numbered_fun

private def conditionalW : NumberedPolyTWitness
    (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) := by
  numbered_fun

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  decisionW.witness.toPolyT

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  unfoldedDecisionW.witness.toPolyT

example : PolyT (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) :=
  conditionalW.witness.toPolyT

#eval decisionW.labels.count
#eval unfoldedDecisionW.labels.count
#eval conditionalW.labels.count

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

example : PolyT GIR.Complexity.PolyTOccurrenceRun.preparationInput :=
  GIR.Complexity.PolyTOccurrenceRun.preparationInput_numbered.witness.toPolyT

example : PolyT GIR.Complexity.PolyTPreparationRun.parameters :=
  GIR.Complexity.PolyTPreparationRun.parameters_numbered.witness.toPolyT

-- Do not force the complete transition table during elaboration.
example : GIR.Contract.V1.Accepts GIR.Complexity.ConstructiveHost.executableMachine :=
  GIR.Complexity.ConstructiveHost.executableMachine_accepts

-- Check the actual assignment witness's connection to the prepared-counter
-- storage certificate, without evaluating its potentially large coefficient.
open GIR.Complexity.ConstructiveHost in
example (E : Nat) : concretePreparedStorageBound E ≤
    concretePreparedStorageWitness.scale * (E+1)^concretePreparedStorageWitness.degree :=
  concretePreparedStorageWitness.le_separate E

end GIRTests.NumberedWitness
