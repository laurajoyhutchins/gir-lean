import GIR.Complexity.Representation.SignedTotals
import ToTuring.Lib.Int
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! First semantic PolyT certificate for an actual GIR operation.
Reuse the two binary natural fields as an encoded pair. No new arithmetic
machine, no host oracle and no modification of SignedTotals.addInt. -/
namespace GIR.Complexity.PolyTSignedTotals

open Groundwork

instance : Enc SignedTotals where
  toV s := Enc.toV (s.positive, s.negative)

/-- The physical encoding of the existing GIR accumulator is the existing
pair encoding; its update is a composition of imported primitives. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
open PolyTWitness in
def addInt_numbered :
    PolyTWitness (fun p : SignedTotals × Int => p.1.addInt p.2) := by
  let f : (Nat × Nat) × Int → Nat × Nat := fun p =>
    bif decide (p.2 < 0) then
      (p.1.1, p.1.2 + p.2.natAbs)
    else
      (p.1.1 + p.2.natAbs, p.1.2)
  let hf : PolyTWitness f := by
    let h : PolyTWitness (fun p : (Nat × Nat) × Int => p.2.natAbs) :=
      natAbs id'.snd
    exact cond' (decide_ltZ id'.snd (const 0))
      (prodMk id'.fst.fst (add id'.fst.snd h))
      (prodMk (add id'.fst.fst h) id'.fst.snd)
  apply PolyTWitness.of_wd hf (fun p : SignedTotals × Int =>
    ((p.1.positive, p.1.negative), p.2))
  · intro p
    rfl
  · intro p
    by_cases h : p.2 < 0 <;>
      simp [f, SignedTotals.addInt, SignedTotals.push, h, wd, Enc.toV]

theorem addInt_poly :
    PolyT (fun p : SignedTotals × Int => p.1.addInt p.2) := addInt_numbered.toPolyT

/-- Same operation's algebraic meaning, from the existing GIR proof. -/
theorem addInt_exact (s : SignedTotals) (z : Int) :
    (s.addInt z).value = s.value + z :=
  SignedTotals.addInt_value s z

#print axioms addInt_poly
#print axioms addInt_exact
end GIR.Complexity.PolyTSignedTotals
