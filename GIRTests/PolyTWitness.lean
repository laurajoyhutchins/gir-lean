import GIR.Complexity.Composition.PolyTWitnessBasic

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
#eval identity.exponent
#eval projection.exponent
#eval replay projection.fragment (wd false) 1000 == some (wd false)

end GIRTests.PolyTWitness
