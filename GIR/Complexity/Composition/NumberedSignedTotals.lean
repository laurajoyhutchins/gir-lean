import GIR.Complexity.Representation.PolyTSignedTotals
import GIR.Complexity.Composition.NumberedWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTSignedTotals
open Groundwork
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def addInt_numbered :
    NumberedPolyTWitness (fun p : SignedTotals × Int => p.1.addInt p.2) := by
  let f : (Nat × Nat) × Int → Nat × Nat := fun p =>
    bif decide (p.2 < 0) then
      (p.1.1, p.1.2 + p.2.natAbs)
    else
      (p.1.1 + p.2.natAbs, p.1.2)
  let hf : NumberedPolyTWitness f := by
    let h : NumberedPolyTWitness (fun p : (Nat × Nat) × Int => p.2.natAbs) :=
      natAbs id'.snd
    exact cond' (decide_ltZ id'.snd (const 0))
      (prodMk id'.fst.fst (add id'.fst.snd h))
      (prodMk (add id'.fst.fst h) id'.fst.snd)
  apply NumberedPolyTWitness.of_wd hf (fun p : SignedTotals × Int =>
    ((p.1.positive, p.1.negative), p.2))
  · intro p
    rfl
  · intro p
    by_cases h : p.2 < 0 <;>
      simp [f, SignedTotals.addInt, SignedTotals.push, h, wd, Enc.toV]

end GIR.Complexity.PolyTSignedTotals
