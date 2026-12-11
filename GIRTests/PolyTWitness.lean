import GIR.Complexity.Composition.PolyTWitnessFold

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
  let rec loop (n : Nat) (c : TM2.Cfg (fun _ : Stk => Sym) P.Λ (Option Sym)) :
      Option (List Sym) :=
    match c.l with
    | none => some (c.stk .main)
    | some _ =>
      match n with
      | 0 => none
      | k+1 => (TM2.step P.m c).bind (loop k)
  loop fuel ⟨some P.entry, none, st input [] [] []⟩

#guard replay identity.fragment (wd false) 100 == some (wd false)
#guard replay constant.fragment (wd false) 100 == some (wd true)
#guard replay pair.fragment (wd false) 1000 == some (wd (false, true))
#guard replay projection.fragment (wd false) 1000 == some (wd false)

-- Force compilation of the data, independently of proof reduction.
#eval identity.exponent ()
-- Deliberately do not force the conservative bound of composed fragments.
#eval replay projection.fragment (wd false) 1000 == some (wd false)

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
#eval replay foldWitness.fragment (wd true) 100000 == some (wd true)

end GIRTests.PolyTWitness
