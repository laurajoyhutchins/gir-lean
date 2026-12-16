import GIR.Complexity.Composition.NumberedMachine
import GIR.Complexity.Composition.ConstructiveHost

namespace GIRTests.NumberedWitness
open Groundwork Groundwork.TM PolyTWitness

private def reverseW : PolyTWitness (fun w : List Bool => w.reverse) :=
  reverse id'

private def directedW : PolyTWitness
    (fun p : Nat × List Nat => p.2.map (fun q => q+p.1)) := by numbered_fun

#eval directedW.labels.count

-- Imported certificates are reused as data, rather than unfolded to
-- reconstruct their machines. Check the migrated declarations against
-- the exact previous compositions, including their label codes.
section DiscoveredComposition
open GIR.Complexity.PolyTAssignmentFactors GIR.Complexity.PolyTContractionRun
open GIR.Complexity.PolyTContractionTable GIR.Complexity.PolyTIncidenceProduction
open GIR.Complexity.PolyTOccupiedCopies

private def discoveredEta : PolyTWitness etaData := by numbered_fun

example : discoveredEta = etaData_numbered := rfl

set_option maxHeartbeats 8000000 in
example : etaData_numbered =
    PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.1.1.2))
      unpackData_numbered (PolyTWitness.prodMk data_numbered
        PolyTWitness.id'.fst.fst.fst.snd) := rfl

set_option maxHeartbeats 8000000 in
example : gammaData_numbered =
    PolyTWitness.comp (g := fun x : ContractInput => (data x,x.1.2))
      unpackData_numbered (PolyTWitness.prodMk data_numbered
        PolyTWitness.id'.fst.snd) := rfl

private def localComposition (f : Nat → Nat) (w : PolyTWitness f) :
    PolyTWitness (fun p : Nat × Bool => f p.1) := by numbered_fun

example (f : Nat → Nat) (w : PolyTWitness f) :
    localComposition f w = PolyTWitness.comp w PolyTWitness.id'.fst := rfl

-- No registration attributes or naming conventions: both definitions
-- are discovered from their elaborated types.
namespace AutoDiscovery

def probe (n : Nat) : Nat := n

def arbitraryCertificate : PolyTWitness probe := id'

def aliasCertificate : PolyTWitness probe := arbitraryCertificate

private def automatic : PolyTWitness probe := by numbered_fun
example : automatic = arbitraryCertificate := rfl

-- The specification is unchanged but the fragment composition is not.
def alternativeCertificate : PolyTWitness probe :=
  PolyTWitness.comp PolyTWitness.id' PolyTWitness.id'

example : PolyTWitness probe := by
  fail_if_success numbered_fun
  exact arbitraryCertificate

example (w : PolyTWitness probe) :
    PolyTWitness probe := by numbered_fun

-- Generic definitions are indexed by the certificate's result type.
-- Retain a composition rather than the identity fragment, so these
-- equalities detect accidental fallback to unfolding the function.
def genericProbe {α : Type} (x : α) : α := x

def genericCertificate {α : Type} [Enc α] :
    PolyTWitness (@genericProbe α) :=
  PolyTWitness.comp PolyTWitness.id' PolyTWitness.id'

private def genericNat : PolyTWitness (@genericProbe Nat) := by numbered_fun
private def genericBool : PolyTWitness (@genericProbe Bool) := by numbered_fun
private def genericType {α : Type} [Enc α] :
    PolyTWitness (@genericProbe α) := by numbered_fun

example : genericNat = genericCertificate := rfl
example : genericBool = genericCertificate := rfl
example {α : Type} [Enc α] : @genericType α _ = genericCertificate := rfl

private def genericNested :
    PolyTWitness (fun p : Nat × Bool => genericProbe (genericProbe p.1)) := by
  numbered_fun

example : genericNested =
    PolyTWitness.comp genericCertificate
      (PolyTWitness.comp genericCertificate PolyTWitness.id'.fst) := rfl

def parameterProbe (n x : Nat) : Nat := x + n

def parameterCertificate (n : Nat) : PolyTWitness (parameterProbe n) :=
  PolyTWitness.add PolyTWitness.id' (PolyTWitness.const n)

private def parameterWitness (n : Nat) : PolyTWitness (parameterProbe n) := by
  numbered_fun

example (n : Nat) : parameterWitness n = parameterCertificate n := rfl

-- Unrelated ordinary arguments are not guessed.
def unresolvedProbe (n : Nat) : Nat := n

def unresolvedCertificate (_n : Nat) : PolyTWitness unresolvedProbe :=
  PolyTWitness.comp PolyTWitness.id' PolyTWitness.id'

private def unresolvedFallback : PolyTWitness unresolvedProbe := by numbered_fun
example : unresolvedFallback = PolyTWitness.id' := rfl

end AutoDiscovery

end DiscoveredComposition

-- Exercise both callback orders with distinct state and element types.
section BoundedFolds
private abbrev FoldInput := List Bool × Nat
private abbrev LeftStep := FoldInput × Nat × Bool
private abbrev RightStep := FoldInput × Bool × Nat

variable (g : FoldInput → Nat → Bool → Nat)
variable (w : PolyTWitness fun p : LeftStep => g p.1 p.2.1 p.2.2)

private def leftPrefix
    (b : PolyTWitness.Bound (fun t => ∀ (x : FoldInput) k,
      len ((x.1.take k).foldl (g x) x.2) ≤ t (len x))) :
    PolyTWitness (fun x : FoldInput => x.1.foldl (g x) x.2) := by numbered_fun

private def leftAdditive
    (b : PolyTWitness.Bound (fun t => ∀ (x : FoldInput) c, ∀ e ∈ x.1,
      len (g x c e) ≤ len c + t (len x))) :
    PolyTWitness (fun x : FoldInput => x.1.foldl (g x) x.2) := by numbered_fun

example (b) : leftPrefix g w b =
    PolyTWitness.foldlBound (g := g) id'.fst id'.snd w b := rfl

example (b) : leftAdditive g w b =
    PolyTWitness.foldlAddBound (g := g) id'.fst id'.snd w b := rfl

-- Two local bounds are ambiguous; do not silently choose one.
example (b₁ _b₂ : PolyTWitness.Bound (fun t => ∀ (x : FoldInput) c, ∀ e ∈ x.1,
    len (g x c e) ≤ len c + t (len x))) :
    PolyTWitness (fun x : FoldInput => x.1.foldl (g x) x.2) := by
  fail_if_success numbered_fun
  clear _b₂
  exact PolyTWitness.foldlAddBound (g := g) id'.fst id'.snd w b₁

variable (h : FoldInput → Bool → Nat → Nat)
variable (v : PolyTWitness fun p : RightStep => h p.1 p.2.1 p.2.2)

private def rightSuffix
    (b : PolyTWitness.Bound (fun t => ∀ (x : FoldInput) k,
      len ((x.1.drop k).foldr (h x) x.2) ≤ t (len x))) :
    PolyTWitness (fun x : FoldInput => x.1.foldr (h x) x.2) := by numbered_fun

private def rightAdditive
    (b : PolyTWitness.Bound (fun t => ∀ (x : FoldInput) c, ∀ e ∈ x.1,
      len (h x e c) ≤ len c + t (len x))) :
    PolyTWitness (fun x : FoldInput => x.1.foldr (h x) x.2) := by numbered_fun

example (b) : rightSuffix h v b =
    PolyTWitness.foldrBound (g := h) id'.fst id'.snd v b := rfl

example (b) : rightAdditive h v b =
    PolyTWitness.foldrAddBound (g := h) id'.fst id'.snd v b := rfl

end BoundedFolds

section SteppedSynthesis
namespace AutoMachine

def initial (b : Bool) : Nat := if b then 1 else 0
def advance (n : Nat) : Nat := n + 1
def result (n : Nat) : Option Nat := some n

def initialCertificate : PolyTWitness initial := by unfold initial; numbered_fun
def advanceCertificate : PolyTWitness advance := by unfold advance; numbered_fun
def resultCertificate : PolyTWitness result := by unfold result; numbered_fun

def machine : Stepped Bool Nat where
  σ := Nat
  init := initial
  step := advance
  out := result

@[instance_reducible] def generated : IsPolyTWitness machine := by derive_machine

example : generated.enc = inferInstanceAs (Enc Nat) := rfl
example : generated.init = initialCertificate := rfl
example : generated.step = advanceCertificate := rfl
example : generated.out = resultCertificate := rfl

-- The new machine preserves the original init and output projections.
def identityStep : Stepped Bool Nat := { machine with step := id }

@[instance_reducible] def updated : IsPolyTWitness identityStep := by derive_machine

example : updated.init = initialCertificate := rfl
example : updated.out = resultCertificate := rfl

opaque unsupported (n : Nat) : Nat := n
def unsupportedMachine : Stepped Bool Nat := { machine with step := unsupported }

example : True := by
  fail_if_success (have : IsPolyTWitness unsupportedMachine := by derive_machine)
  trivial

example (w : PolyTWitness unsupported) : IsPolyTWitness unsupportedMachine := by
  derive_machine

end AutoMachine

-- Preserve the exact previous operation certificates for the actual
-- preparation machine, not merely their propositional correctness.
open GIR.Complexity.PolyTPreparationRun in
set_option maxHeartbeats 8000000 in
example : preparation_numbered.init =
    PolyTWitness.comp (g := parameters) begin_numbered parameters_numbered := rfl

open GIR.Complexity.PolyTPreparationRun in
example : preparation_numbered.step = advance_numbered := rfl

open GIR.Complexity.PolyTPreparationRun in
set_option maxHeartbeats 8000000 in
example : preparation_numbered.out =
    PolyTWitness.sumCore (PolyTWitness.const (none : Option Output) :
      PolyTWitness (fun _ : Active => none)) (PolyTWitness.some' PolyTWitness.id') := rfl

end SteppedSynthesis

namespace MigrationAudit

def identity (n : Nat) : Nat := n
def original : PolyTWitness identity := PolyTWitness.id'
def alias : PolyTWitness identity := original

-- The same mathematical result does not imply the same compiler data.
def different : PolyTWitness identity :=
  PolyTWitness.comp PolyTWitness.id' PolyTWitness.id'

-- A data-valued witness can exist without a usable direct local witness
-- or an automatically synthesizable function expression.
def unsupported (f : Nat → Nat) (provider : Unit → PolyTWitness f) :
    PolyTWitness f := provider ()

end MigrationAudit

set_option maxHeartbeats 8000000 in
#assert_witness_synthesis GIRTests.NumberedWitness.MigrationAudit.original "equivalent"
set_option maxHeartbeats 8000000 in
#assert_witness_synthesis GIRTests.NumberedWitness.MigrationAudit.alias "equivalent"
set_option maxHeartbeats 8000000 in
#assert_witness_synthesis GIRTests.NumberedWitness.MigrationAudit.different "different"
set_option maxHeartbeats 8000000 in
#assert_witness_synthesis GIRTests.NumberedWitness.MigrationAudit.unsupported "failed"
set_option maxHeartbeats 8000000 in
#assert_witness_synthesis GIRTests.NumberedWitness.AutoMachine.generated "equivalent"




-- Exercise the actual constant behind the exported decide alias, its
-- unfolded recursor, and a Boolean conditional on a decidable predicate.
private def decisionW : PolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  numbered_fun

private def unfoldedDecisionW : PolyTWitness
    (fun p : Nat × Nat => decide (p.1 = p.2)) := by
  unfold Decidable.decide
  numbered_fun

private def conditionalW : PolyTWitness
    (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) := by
  numbered_fun

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  decisionW.toPolyT

example : PolyT (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  unfoldedDecisionW.toPolyT

example : PolyT (fun p : Nat × Nat => if p.1 < p.2 then p.1 else p.2) :=
  conditionalW.toPolyT

#eval decisionW.labels.count
#eval unfoldedDecisionW.labels.count
#eval conditionalW.labels.count

private def additionW : PolyTWitness (fun p : Nat × Nat => p.1+p.2) :=
  add (fst id') (snd id')

-- Force executable label codes through fold, list and binary arithmetic.
#eval reverseW.labels.count
#eval additionW.labels.count

example : PolyT (fun p : Nat × Nat => p.1+p.2) := additionW.toPolyT
open GIR.Complexity.ContractInput GIR.Complexity.ContractAnswer GIR.Complexity.RawCounter

example : PolyT parse := parse_numbered.toPolyT
example : PolyT narrow := narrow_numbered.toPolyT
example : PolyT answer := answer_numbered.toPolyT
#eval answer_numbered.labels.count

example : PolyT GIR.Complexity.PolyTOccurrenceRun.preparationInput :=
  GIR.Complexity.PolyTOccurrenceRun.preparationInput_numbered.toPolyT

example : PolyT GIR.Complexity.PolyTPreparationRun.parameters :=
  GIR.Complexity.PolyTPreparationRun.parameters_numbered.toPolyT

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
