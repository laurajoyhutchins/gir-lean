import GIR.Complexity.Representation.PolyTOwnedFold
import ToTuring.Lib.List2
import GIR.Algebra.ListCoefficients

/-! Typed signed readout of the contiguous owned suffix of the actual
coefficient list. Direct refinement supplies the exact table shape. -/
namespace GIR.Complexity.PolyTDenseReadout
open Groundwork PolyTSignedTotals PolyTOwnedFold

theorem accumulateCells_poly :
    PolyT (fun p : List Int × SignedTotals => accumulateCells p.2 p.1) := by
  unfold accumulateCells
  refine PolyT.foldl_add
    (g := fun (_ : List Int × SignedTotals) (a : SignedTotals) (z : Int) => a.addInt z)
    (by fun_prop) (by fun_prop) ?_
    ⟨fun n => n+4, PB.id'.add (PB.const 4), ?_⟩
  · exact PolyT.comp
      (g := fun p : (List Int × SignedTotals) × SignedTotals × Int => (p.2.1,p.2.2))
      addInt_poly (by fun_prop)
  · intro p a z hz
    have hm := len_le_of_mem hz
    have hi : len p.1 ≤ len p := by
      rcases p with ⟨xs,a⟩
      exact encoded_fst_le xs a
    have hs := addInt_len a z
    change len (a.addInt z) ≤ len a + (len p+4)
    omega

/-- Read only the final cap+1 entries, in increasing index order.
No ownership flags, exponent keys or uncharged integer accumulation. -/
def ownedSuffix (cap : Nat) (xs : List Int) (a : SignedTotals) : SignedTotals :=
  accumulateCells a (xs.drop (xs.length - (cap+1)))

theorem ownedSuffix_value (cap : Nat) (xs : List Int) (a : SignedTotals) :
    (ownedSuffix cap xs a).value = a.value + (xs.drop (xs.length - (cap+1))).sum :=
  accumulateCells_value _ _

theorem ownedSuffix_poly :
    PolyT (fun p : Nat × List Int × SignedTotals => ownedSuffix p.1 p.2.1 p.2.2) := by
  unfold ownedSuffix
  exact PolyT.comp
    (g := fun p : Nat × List Int × SignedTotals =>
      (p.2.1.drop (p.2.1.length - (p.1+1)),p.2.2))
    accumulateCells_poly (by fun_prop)

open GIR.Algebra.OwnershipQuotient

/-- The actual signed readout is the owned quotient observation. -/
theorem ownedSuffix_refines (cap axis : Nat) (p : GIR.Algebra.Poly) (xs : List Int)
    (a : SignedTotals) (h : ListRefines cap axis p xs) :
    (ownedSuffix cap xs a).value = a.value + GIR.Algebra.ownedSum cap axis p := by
  rw [ownedSuffix_value,list_owned_refines cap axis p xs h]

example : (ownedSuffix 1 [9, -7, 2, -3] ⟨0,0⟩).value = -1 := by decide
example : (ownedSuffix 0 [4, -2, 0] ⟨2,1⟩).value = 1 := by decide
example : (ownedSuffix 3 [] ⟨2,5⟩).value = -3 := by decide

#print axioms accumulateCells_poly
#print axioms ownedSuffix_poly
#print axioms ownedSuffix_refines
end GIR.Complexity.PolyTDenseReadout
