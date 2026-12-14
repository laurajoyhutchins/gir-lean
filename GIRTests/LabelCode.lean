import GIR.Complexity.Composition.FiniteReplay
import GIR.Complexity.Composition.ConstructiveHost
import GIR.Complexity.Composition.HostRoundSpace
import GIR.Complexity.Composition.NumberedPolyTWitness

namespace GIRTests.LabelCode
open Groundwork Groundwork.TM Groundwork.TM.LabelCode Turing

-- Direct frozen-semantics smoke test, independent of the compiler host.
private def haltProgram : GIR.Contract.V1.Program where
  stackMax := 0
  labelMax := 0
  stateMax := 0
  inputStack := 0
  outputStack := 0
  main := 0
  initialState := 0
  m := fun _ => TM2.Stmt.halt

#guard GIR.Complexity.FiniteReplay.run haltProgram [true, false, true] 0 == none
#guard GIR.Complexity.FiniteReplay.run haltProgram [true, false, true] 1 ==
  some (1, [true, false, true])
#guard GIR.Complexity.FiniteReplay.run haltProgram [] 2 == some (1, [])

private def skip2 : Host.FrIO := Host.skip.seq Host.skip
private def skip2Labels : LabelCode skip2.Λ := sum unit unit
private def skip2Program := program skip2 skip2Labels

#guard skip2Labels.count == 2
#guard (skip2Labels.equiv (.inl () : skip2.Λ)).val == 0
#guard (skip2Labels.equiv (.inr () : skip2.Λ)).val == 1
#guard skip2Program.labelMax == 1
#guard prologue.count == 5
#guard output.count == 4

private def replay : IO Unit := do
  let P := skip2Program
  let input := [true, false, true]
  let c₀ := initList P.toFinTM2 input
  let some c₁ := TM2.step P.m c₀ | throw (IO.userError "first transition missing")
  let some c₂ := TM2.step P.m c₁ | throw (IO.userError "second transition missing")
  unless c₁.l.isSome && c₂.l.isNone && c₂.stk P.outputStack == input do
    throw (IO.userError "composed label replay mismatch")

#eval replay

-- Compute the size and endpoints of the label tree without materializing
-- a list of its labels or invoking the classical Fintype equivalence.
private def labels : (n : Nat) → Type
  | 0 => Unit
  | n+1 => labels n ⊕ labels n

private def codes : (n : Nat) → LabelCode (labels n)
  | 0 => unit
  | n+1 => let c := codes n; sum c c

#eval (codes 20).count
#guard (codes 10).count == 1024

open Groundwork GIR.Contract.V1

-- The complete host/output/lowering pipeline on a small concrete typed machine.
-- This is a compiler fixture, not a replacement counting algorithm.
private def echo : Stepped Word Word where
  σ := Word
  init := id
  step := id
  out := some

private def echoInit : NumberedPolyTWitness (id : Word → Word) := NumberedPolyTWitness.id'
private def echoStep : NumberedPolyTWitness (id : Word → Word) := NumberedPolyTWitness.id'
private def echoResult : NumberedPolyTWitness (some : Word → Option Word) :=
  NumberedPolyTWitness.some' NumberedPolyTWitness.id'

private def echoNumbered : NumberedStepped echo where
  enc := inferInstanceAs (Enc Word)
  carried := inferInstanceAs (Carried Word)
  init := echoInit
  step := echoStep
  out := echoResult

private def echoWitness := GIR.Complexity.ConstructiveHost.Witness.ofNumbered echoNumbered

private def echoProgram : Program := GIR.Complexity.ConstructiveHost.program echoWitness

#eval show IO Unit from do
  let P := echoProgram
  let input := [true, false, true]
  let some (steps, output) := GIR.Complexity.FiniteReplay.run P input 100000
    | throw (IO.userError "full constructive host replay exhausted its budget")
  unless output == input && steps > 0 do
    throw (IO.userError "full constructive host replay mismatch")
  unless GIR.Complexity.FiniteReplay.run P input (steps - 1) == none do
    throw (IO.userError "finite replay accepted an insufficient budget")
  unless GIR.Complexity.FiniteReplay.run P input steps == some (steps, input) do
    throw (IO.userError "finite replay failed at the exact transition budget")

/-- The generated cost is tied to the same executable compiler fixture. -/
example (x : Word) (T S : Nat) (h : echo.Runs x T S x) :
    HaltsWithin echoProgram x x
      (echoWitness.resources.programTime T (x.length+S)) :=
  GIR.Complexity.ConstructiveHost.program_within_derived echoWitness x T S x h

/-- The same executable fixture has a prefix-wide storage certificate
independent of the supplied typed-step allowance. -/
example (x : Word) (T S : Nat) (h : echo.Runs x T S x) :
    ∃ t ≤ echoWitness.resources.programTime T (x.length+S),
      GIR.Complexity.PeakRuns.CheckedRun (TM2.step echoProgram.m)
        (GIR.Complexity.PeakRuns.StackOK
          (GIR.Complexity.HostRoundSpace.workspace echoWitness (x.length+S)))
        (initList echoProgram.toFinTM2 x) t (haltList echoProgram.toFinTM2 x) :=
  GIR.Complexity.HostRoundSpace.program_peak echoWitness x T S x h

-- Numbering is now owned by the underlying fragment. Compare the ordinary
-- compiler with the independently constructed numbered witness.
private def ordinaryPair : PolyTWitness (fun x : Bool => (x, true)) :=
  PolyTWitness.prodMk PolyTWitness.id' (PolyTWitness.const true)

private def numberedPair : NumberedPolyTWitness (fun x : Bool => (x, true)) :=
  NumberedPolyTWitness.prodMk NumberedPolyTWitness.id' (NumberedPolyTWitness.const true)

#guard (ordinaryPair.deferred.numbering ()).map (fun c => c.count) ==
  some numberedPair.labels.count

#guard ((PolyTWitness.id' (α := Bool)).deferred.numbering ()).isSome
#guard !((DeferredFrag.ofFrag (pushW [])).numbering ()).isSome

private def recoveredPair : NumberedPolyTWitness (fun x : Bool => (x, true)) :=
  NumberedPolyTWitness.ofCodedWitness ordinaryPair (by rfl)

#guard recoveredPair.labels.count == numberedPair.labels.count

private def ordinaryReverse : PolyTWitness (fun w : List Bool => w.reverse) :=
  PolyTWitness.reverse PolyTWitness.id'

private def numberedReverse : NumberedPolyTWitness (fun w : List Bool => w.reverse) :=
  NumberedPolyTWitness.reverse NumberedPolyTWitness.id'

#guard (ordinaryReverse.deferred.numbering ()).map (fun c => c.count) ==
  some numberedReverse.labels.count

end GIRTests.LabelCode
