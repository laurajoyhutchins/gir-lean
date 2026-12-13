import GIR.Complexity.Polynomial.PolyTDenseConvolution
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedDensePair

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTDenseConvolution
open Groundwork GIR.Algebra.OwnershipQuotient
open GIR.Algebra.DensePairUpdate PolyTDensePair
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def pairUpdate_numbered :
    NumberedPolyTWitness (fun p : RowInput × List Int × Nat =>
      pairUpdate p.1.1 p.1.2.1 p.2.2 p.2.1) := by
  let ht := NumberedPolyTWitness.comp
    (g := fun p : RowInput × List Int × Nat =>
      (p.1.1.1,p.1.2.1,p.2.2,p.1.1.2.1)) targetFold_numbered (by numbered_fun)
  let hx : NumberedPolyTWitness (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.1.getD p.1.2.1 0) := by numbered_fun
  let hy : NumberedPolyTWitness (fun p : RowInput × List Int × Nat =>
      p.1.1.2.2.2.getD p.2.2 0) := by numbered_fun
  let ha : NumberedPolyTWitness (fun p : RowInput × List Int × Nat => p.2.1) := by numbered_fun
  exact NumberedPolyTWitness.comp update_numbered (NumberedPolyTWitness.prodMk ht (NumberedPolyTWitness.prodMk hx (NumberedPolyTWitness.prodMk hy ha)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def row_numbered :
    NumberedPolyTWitness (fun p : RowInput => row p.1 p.2.1 p.2.2) := by
  let hr : NumberedPolyTWitness (fun p : RowInput => p.1.2.2.2) := by numbered_fun
  let hl := NumberedPolyTWitness.reverse (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length hr))
  unfold row
  refine NumberedPolyTWitness.foldlAddBound
    (g := fun (p : RowInput) a j => pairUpdate p.1 p.2.1 j a)
    hl (by numbered_fun) pairUpdate_numbered
    ⟨fun n => n+2*len (0 : Int), PBWitness.id'.add (PBWitness.const _), ?_⟩
  intro p a j hj
  have h := pairUpdate_len p.1 p.2.1 j a
  rcases p with ⟨p,i,acc⟩
  simp only [len_pair] at *
  exact h.trans (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def convolution_numbered : NumberedPolyTWitness convolution := by
  let hl : NumberedPolyTWitness (fun p : Context => p.2.2.1) := by numbered_fun
  let hi := NumberedPolyTWitness.reverse (NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length hl))
  unfold convolution
  refine NumberedPolyTWitness.foldlAddBound (g := fun (p : Context) a i => row p i a)
    hi (by numbered_fun) ?_
    ⟨fun n => n*(n+2*len (0 : Int)), PBWitness.id'.mul (PBWitness.id'.add (PBWitness.const _)), ?_⟩
  · exact NumberedPolyTWitness.comp
      (g := fun p : Context × List Int × Nat => (p.1,p.2.2,p.2.1))
      row_numbered (by numbered_fun)
  · intro p a i hi
    exact row_len p i a

end GIR.Complexity.PolyTDenseConvolution
