import GIR.Complexity.Representation.PolyTOwnedFold
import ToTuring.Lib.List2

/-! Typed signed readout of the contiguous owned suffix of a dense table.
The list is the compiler encoding view, not a second polynomial algebra.
The caller must establish the table shape and its refinement to ownedTable. -/
namespace GIR.Complexity.PolyTDenseReadout
open Groundwork PolyTSignedTotals PolyTOwnedFold

def foldCoefficients (xs : List Int) (a : SignedTotals) : SignedTotals :=
  xs.foldl (fun acc z => acc.addInt z) a

theorem foldCoefficients_value (xs : List Int) (a : SignedTotals) :
    (foldCoefficients xs a).value = a.value + xs.sum := by
  induction xs generalizing a with
  | nil => simp [foldCoefficients]
  | cons z zs ih =>
    change (foldCoefficients zs (a.addInt z)).value = a.value + (z :: zs).sum
    rw [ih, SignedTotals.addInt_value, List.sum_cons]
    omega

theorem foldCoefficients_poly :
    PolyT (fun p : List Int × SignedTotals => foldCoefficients p.1 p.2) := by
  unfold foldCoefficients
  refine PolyT.foldl_add
    (g := fun (_ : List Int × SignedTotals) (a : SignedTotals) (z : Int) => a.addInt z)
    (by fun_prop) (by fun_prop) ?_
    ⟨fun n => n+4, PB.id'.add (PB.const 4), ?_⟩
  · exact PolyT.comp
      (g := fun p : (List Int × SignedTotals) × SignedTotals × Int => (p.2.1,p.2.2))
      addInt_poly (by fun_prop)
  · intro p a z hz
    have hm := len_le_of_mem hz
    have hi := encoded_fst_le p.1 p.2
    have hs := addInt_len a z
    omega

/-- Read only the final cap+1 entries, in increasing index order.
No ownership flags, exponent keys or uncharged integer accumulation. -/
def ownedSuffix (cap : Nat) (xs : List Int) (a : SignedTotals) : SignedTotals :=
  foldCoefficients (xs.drop (xs.length - (cap+1))) a

theorem ownedSuffix_value (cap : Nat) (xs : List Int) (a : SignedTotals) :
    (ownedSuffix cap xs a).value = a.value + (xs.drop (xs.length - (cap+1))).sum :=
  foldCoefficients_value _ _

theorem ownedSuffix_poly :
    PolyT (fun p : Nat × List Int × SignedTotals => ownedSuffix p.1 p.2.1 p.2.2) := by
  unfold ownedSuffix
  exact PolyT.comp
    (g := fun p : Nat × List Int × SignedTotals =>
      (p.2.1.drop (p.2.1.length - (p.1+1)),p.2.2))
    foldCoefficients_poly (by fun_prop)

example : (ownedSuffix 1 [9, -7, 2, -3] ⟨0,0⟩).value = -1 := by decide
example : (ownedSuffix 0 [4, -2, 0] ⟨2,1⟩).value = 1 := by decide
example : (ownedSuffix 3 [] ⟨2,5⟩).value = -3 := by decide

#print axioms foldCoefficients_value
#print axioms foldCoefficients_poly
#print axioms ownedSuffix_poly
end GIR.Complexity.PolyTDenseReadout
