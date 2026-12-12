import GIR.Complexity.Representation.SignedTotals
import ToTuring.Lib.Int

/-! First semantic PolyT certificate for an actual GIR operation.
Reuse the two binary natural fields as an encoded pair. No new arithmetic
machine, no host oracle and no modification of SignedTotals.addInt. -/
namespace GIR.Complexity.PolyTSignedTotals

open Groundwork

instance : Enc SignedTotals where
  toV s := Enc.toV (s.positive, s.negative)

/-- The physical encoding of the existing GIR accumulator is the existing
pair encoding; its update is a composition of imported primitives. -/
theorem addInt_poly :
    PolyT (fun p : SignedTotals × Int => p.1.addInt p.2) := by
  let f : (Nat × Nat) × Int → Nat × Nat := fun p =>
    bif decide (p.2 < 0) then
      (p.1.1, p.1.2 + p.2.natAbs)
    else
      (p.1.1 + p.2.natAbs, p.1.2)
  have hf : PolyT f := by
    dsimp [f]
    fun_prop
  apply PolyT.of_wd hf (fun p : SignedTotals × Int =>
    ((p.1.positive, p.1.negative), p.2))
  · intro p
    rfl
  · intro p
    by_cases h : p.2 < 0 <;>
      simp [f, SignedTotals.addInt, SignedTotals.push, h, wd, Enc.toV]

/-- Same operation's algebraic meaning, from the existing GIR proof. -/
theorem addInt_exact (s : SignedTotals) (z : Int) :
    (s.addInt z).value = s.value + z :=
  SignedTotals.addInt_value s z

#print axioms addInt_poly
#print axioms addInt_exact
end GIR.Complexity.PolyTSignedTotals
