import GIR.Complexity.Composition.PolyTWitnessInt

namespace GIRTests.PolyTWitness
open Groundwork Groundwork.TM Turing

def identity : PolyTWitness (fun x : Bool => x) := PolyTWitness.id'

def constant : PolyTWitness (fun _ : Bool => true) := PolyTWitness.const true

def pair : PolyTWitness (fun x : Bool => (x, true)) :=
  PolyTWitness.prodMk identity constant

def projection : PolyTWitness (fun x : Bool => (x, true).1) :=
  PolyTWitness.fst pair

example : PolyT (fun x : Bool => (x, true).1) := projection.toPolyT

/-- Snapshot all four stacks after a TM2 step. This is extensionally the
same configuration, but prevents Function.update closures retaining the
entire previous stack-function history during native replay. -/
def compact {Λ : Type} (c : TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym)) :
    TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym) :=
  ⟨c.l, c.var, st (c.stk .main) (c.stk .a) (c.stk .b) (c.stk .cnt)⟩

theorem compact_eq {Λ : Type} (c : TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym)) :
    compact c = c := by
  cases c with
  | mk l v S =>
    have h : st (S .main) (S .a) (S .b) (S .cnt) = S := by
      funext k
      cases k <;> rfl
    simp only [compact, h]

/-- Native replay with an independent test fuel and an observed transition count.
The supplied transition function may be the original or its proved fused form.
The compact and raw modes have identical mathematical transitions. -/
def replayCountWith {Λ : Type} (entry : Λ)
    (step : TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym) →
      Option (TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym)))
    (input : List Sym) (fuel : Nat) (normalize : Bool) :
    Option (List Sym) × Nat :=
  let frame : List Sym := wd ([true, false] : List Bool)
  let a : List Sym := wd true
  let b : List Sym := wd false
  let counter : List Sym := [.L, .R]
  let rec loop (n used : Nat) (c : TM2.Cfg (fun _ : Stk => Sym) Λ (Option Sym)) :
      Option (List Sym) × Nat :=
    match c.l with
    | none =>
      if c.var == none && c.stk .a == a && c.stk .b == b && c.stk .cnt == counter then
        let output := c.stk .main
        if output.length >= frame.length && output.drop (output.length - frame.length) == frame then
          (some (output.take (output.length - frame.length)), used)
        else (none, used)
      else (none, used)
    | some _ =>
      match n with
      | 0 => (none, used)
      | k+1 =>
        match step c with
        | none => (none, used)
        | some c' => loop k (used+1) (if normalize then compact c' else c')
  loop fuel 0 ⟨some entry, none, st (input ++ frame) a b counter⟩

def replayCount (P : Fr) (input : List Sym) (fuel : Nat) (normalize : Bool) :=
  replayCountWith P.entry (TM2.step P.m) input fuel normalize

/-- Execute the deferred fragment without rebuilding placed statements at every step. -/
def replayCountDeferred (P : DeferredFrag (fun _ : Stk => Sym) (Option Sym))
    (input : List Sym) (fuel : Nat) (normalize : Bool) :=
  replayCountWith P.entry P.step input fuel normalize

/-- Every output, failure, and transition count is preserved, for every fuel. -/
theorem replayCountDeferred_eq (P : DeferredFrag (fun _ : Stk => Sym) (Option Sym))
    (input : List Sym) (fuel : Nat) (normalize : Bool) :
    replayCountDeferred P input fuel normalize = replayCount P.force input fuel normalize := by
  unfold replayCountDeferred replayCount
  rw [P.step_force]
  rfl

def replay (P : Fr) (input : List Sym) (fuel : Nat) : Option (List Sym) :=
  (replayCount P input fuel true).1

/-- Prevent the caller from combining retrieval and simulation in the timing
measurement. No resource exponent or full label enumeration is forced. -/
@[noinline] def obtainFragment (make : Unit → DeferredFrag (fun _ : Stk => Sym) (Option Sym)) :=
  make ()

def profileReplay (name : String)
    (make : Unit → DeferredFrag (fun _ : Stk => Sym) (Option Sym))
    (input expected : List Sym) (fuel : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let P := obtainFragment make
  -- Force the entry instruction as well as the outer fragment.
  let entryTag := match P.m P.entry with
    | .push .. => "push"
    | .peek .. => "peek"
    | .pop .. => "pop"
    | .load .. => "load"
    | .branch .. => "branch"
    | .goto .. => "goto"
    | .halt => "halt"
  let built ← IO.monoMsNow
  IO.println s!"{name}: fragment retrieval and entry lookup={built-start}ms ({entryTag})"
  let prefixFuel := min fuel 1000
  let rawStart ← IO.monoMsNow
  let raw := replayCount P.force input prefixFuel false
  let rawEnd ← IO.monoMsNow
  let fast := replayCount P.force input prefixFuel true
  let fastEnd ← IO.monoMsNow
  let fused := replayCountDeferred P input prefixFuel true
  unless raw == fast && fast == fused do
    throw (IO.userError s!"{name}: raw/compact/fused prefix disagreement")
  IO.println s!"{name}: prefix {raw.2} steps, raw={rawEnd-rawStart}ms compact={fastEnd-rawEnd}ms"
  let runStart ← IO.monoMsNow
  let (actual, steps) := replayCountDeferred P input fuel true
  let runEnd ← IO.monoMsNow
  IO.println s!"{name}: fused replay {steps} TM2 steps in {runEnd-runStart}ms"
  unless actual == some expected do
    throw (IO.userError s!"{name}: incorrect output or exhausted test fuel")


private def requireReplay (ok : Bool) : IO Unit := do
  unless ok do
    throw (IO.userError "PolyT witness replay mismatch or fuel exhausted")


def branchWitness : PolyTWitness (fun x : Bool => bif x then false else true) :=
  PolyTWitness.cond' identity (PolyTWitness.const false) constant

def listWitness : PolyTWitness (fun _ : Bool => [false, true]) :=
  PolyTWitness.const [false, true]

/-- A fixed list and an accumulator updated by the current element. -/
def foldWitness : PolyTWitness (fun x : Bool =>
    ([false, true] : List Bool).foldl (fun _ e => e) x) :=
  PolyTWitness.foldl_add listWitness identity (PolyTWitness.snd (PolyTWitness.snd PolyTWitness.id'))
    (PBWitness.const 1) (by intro x c e he; cases c <;> cases e <;> decide)


def addWitness : PolyTWitness (fun p : Nat × Nat => p.1 + p.2) :=
  PolyTWitness.add (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd PolyTWitness.id')

def listReverseWitness : PolyTWitness (fun xs : List Bool => xs.reverse) :=
  PolyTWitness.reverse PolyTWitness.id'


/-- Execute the existing fragment regression cases once after compilation.
The finite fuel is a test limit only; no acceptance theorem depends on it. -/
def runChecks : IO Unit := do
  -- Force compilation of the data, independently of proof reduction.
  IO.println (identity.exponent ())
  requireReplay (replay identity.fragment (wd false) 100 == some (wd false))
  requireReplay (replay constant.fragment (wd false) 100 == some (wd true))
  requireReplay (replay pair.fragment (wd false) 1000 == some (wd (false, true)))
  requireReplay (replay projection.fragment (wd false) 1000 == some (wd false))
  requireReplay (replay branchWitness.fragment (wd false) 10000 == some (wd true))
  requireReplay (replay branchWitness.fragment (wd true) 10000 == some (wd false))
  requireReplay (replay foldWitness.fragment (wd false) 100000 == some (wd true))
  requireReplay (replay foldWitness.fragment (wd true) 100000 == some (wd true))
  requireReplay (replay listReverseWitness.fragment (wd ([false, true] : List Bool)) 100000 == some (wd ([true, false] : List Bool)))
  profileReplay "add(2,3)" (fun _ => addWitness.deferred) (wd ((2, 3) : Nat × Nat)) (wd (5 : Nat)) 1000000
  IO.println "PolyT witness fragment checks passed"

/-- Resource arithmetic must not turn a linear affine expression into
a high-degree polynomial merely because its coefficient is large. -/
private def affine := ((PBWitness.const 100).mul PBWitness.id').add (PBWitness.const 7)
#guard affine.scale == 107
#guard affine.degree == 1
#guard (affine.comp affine).degree == 1
#guard (affine.mul affine).degree == 2
#guard (PBWitness.const 1000000).degree == 0

example (n : Nat) : 100*n+7 ≤ 107*(n+1)^1 :=
  affine.le_separate n

-- Identity needs a constant number of transitions, but its output length
-- is linear. The composition rule must not charge the latter as time.
#guard identity.timeParameters () == (1,0)
#guard identity.outputParameters () == (1,1)

private def twiceIdentity : PolyTWitness (fun x : Bool => x) :=
  PolyTWitness.comp identity identity

#guard (twiceIdentity.timeParameters ()).2 == 0
#guard (twiceIdentity.outputParameters ()).2 == 1

-- A constant may have a large output word, but its output-size degree is zero.
#guard (constant.outputParameters ()).2 == 0
#guard (pair.outputParameters ()).2 == 1

end GIRTests.PolyTWitness
