import GIR.Complexity.Composition.PolyTWitnessNat

namespace GIRTests.PolyTWitness
open Groundwork Groundwork.TM Turing

def identity : PolyTWitness (fun x : Bool => x) := PolyTWitness.id'

def constant : PolyTWitness (fun _ : Bool => true) := PolyTWitness.const true

def pair : PolyTWitness (fun x : Bool => (x, true)) :=
  PolyTWitness.prodMk identity constant

def projection : PolyTWitness (fun x : Bool => (x, true).1) :=
  PolyTWitness.fst pair

example : PolyT (fun x : Bool => (x, true).1) := projection.toPolyT

/-- Exercise actual fragment instructions under the pinned Mathlib semantics.
The independent finite fuel is only a test limit, not part of the proof. -/
def replay (P : Fr) (input : List Sym) (fuel : Nat) : Option (List Sym) :=
  let frame : List Sym := wd ([true, false] : List Bool)
  let a : List Sym := wd true
  let b : List Sym := wd false
  let counter : List Sym := [.L, .R]
  let rec loop (n : Nat) (c : TM2.Cfg (fun _ : Stk => Sym) P.Λ (Option Sym)) :
      Option (List Sym) :=
    match c.l with
    | none =>
      if c.var == none && c.stk .a == a && c.stk .b == b && c.stk .cnt == counter then
        let output := c.stk .main
        if output.length >= frame.length && output.drop (output.length - frame.length) == frame then
          some (output.take (output.length - frame.length))
        else none
      else none
    | some _ =>
      match n with
      | 0 => none
      | k+1 => (TM2.step P.m c).bind (loop k)
  loop fuel ⟨some P.entry, none, st (input ++ frame) a b counter⟩

#guard replay identity.fragment (wd false) 100 == some (wd false)
#guard replay constant.fragment (wd false) 100 == some (wd true)
#guard replay pair.fragment (wd false) 1000 == some (wd (false, true))
#guard replay projection.fragment (wd false) 1000 == some (wd false)

-- Force compilation of the data, independently of proof reduction.
#eval identity.exponent ()
-- Deliberately do not force the conservative bound of composed fragments.
#eval do
  unless (replay projection.fragment (wd false) 1000 == some (wd false)) do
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

#guard replay branchWitness.fragment (wd false) 10000 == some (wd true)
#guard replay branchWitness.fragment (wd true) 10000 == some (wd false)
#guard replay foldWitness.fragment (wd false) 100000 == some (wd true)
#eval do
  unless (replay foldWitness.fragment (wd true) 100000 == some (wd true)) do
    throw (IO.userError "PolyT witness replay mismatch or fuel exhausted")

def addWitness : PolyTWitness (fun p : Nat × Nat => p.1 + p.2) :=
  PolyTWitness.add (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd PolyTWitness.id')

def listReverseWitness : PolyTWitness (fun xs : List Bool => xs.reverse) :=
  PolyTWitness.reverse PolyTWitness.id'

#eval do
  unless (replay listReverseWitness.fragment (wd ([false, true] : List Bool)) 100000 == some (wd ([true, false] : List Bool))) do
    throw (IO.userError "PolyT witness replay mismatch or fuel exhausted")
#eval do
  unless (replay addWitness.fragment (wd ((2, 3) : Nat × Nat)) 1000000 == some (wd (5 : Nat))) do
    throw (IO.userError "PolyT witness replay mismatch or fuel exhausted")

end GIRTests.PolyTWitness
