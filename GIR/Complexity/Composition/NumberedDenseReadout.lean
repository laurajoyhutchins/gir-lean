import GIR.Complexity.Representation.PolyTDenseReadout
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedSignedTotals

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTDenseReadout
open Groundwork PolyTSignedTotals PolyTOwnedFold
open GIR.Algebra.OwnershipQuotient
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def accumulateCells_numbered :
    NumberedPolyTWitness (fun p : List Int × SignedTotals => accumulateCells p.2 p.1) := by
  unfold accumulateCells
  refine NumberedPolyTWitness.foldlAddBound
    (g := fun (_ : List Int × SignedTotals) (a : SignedTotals) (z : Int) => a.addInt z)
    (by numbered_fun) (by numbered_fun) ?_
    ⟨fun n => n+4, PBWitness.id'.add (PBWitness.const 4), ?_⟩
  · exact NumberedPolyTWitness.comp
      (g := fun p : (List Int × SignedTotals) × SignedTotals × Int => (p.2.1,p.2.2))
      addInt_numbered (by numbered_fun)
  · intro p a z hz
    have hm := len_le_of_mem hz
    have hi : len p.1 ≤ len p := by
      rcases p with ⟨xs,a⟩
      exact encoded_fst_le xs a
    have hs := addInt_len a z
    change len (a.addInt z) ≤ len a + (len p+4)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def ownedSuffix_numbered :
    NumberedPolyTWitness (fun p : Nat × List Int × SignedTotals => ownedSuffix p.1 p.2.1 p.2.2) := by
  unfold ownedSuffix
  exact NumberedPolyTWitness.comp
    (g := fun p : Nat × List Int × SignedTotals =>
      (p.2.1.drop (p.2.1.length - (p.1+1)),p.2.2))
    accumulateCells_numbered (by numbered_fun)

open GIR.Algebra.OwnershipQuotient

end GIR.Complexity.PolyTDenseReadout
