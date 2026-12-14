import GIRSignedFold
import GIR.Complexity.Composition.NumberedAssignmentFactors

namespace GIR.Complexity.PolyTRows
open Groundwork
abbrev Rows := List Int × List Int
/-- Exactly the signed addition used by the dense compiler. The numbered
witness preserves the existing executable fragment and label enumeration;
no new signed arithmetic compiler or proof-side witness extraction. -/
def zipWithAdd_numbered :
    NumberedPolyTWitness (fun p : Rows => List.zipWith (·+·) p.1 p.2) :=
  PolyTAssignmentFactors.addData_numbered

theorem zipWithAdd_poly : PolyT (fun p : Rows => List.zipWith (·+·) p.1 p.2) :=
  zipWithAdd_numbered.witness.toPolyT

#print axioms zipWithAdd_numbered
#print axioms zipWithAdd_poly

/-- Signed row addition has additive encoded-size growth. -/
theorem zipWithAdd_len (xs ys : List Int) : len (List.zipWith (·+·) xs ys) ≤ len xs + len ys := by
  induction xs generalizing ys with
  | nil => simp [len_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [len_nil]
    | cons y ys =>
      have h := ih ys
      have hz := GIR.AnthropicProbe.signedAdd_len x y
      change len ((x+y)::List.zipWith (·+·) xs ys) ≤ len (x::xs) + len (y::ys)
      simp only [len_cons] at *
      omega

abbrev TailInput := List Int × List (List Int)
abbrev TailStep := TailInput × List Int × List Int

private def tailStep :
    NumberedPolyTWitness (fun p : TailStep => List.zipWith (·+·) p.2.1 p.2.2) :=
  NumberedPolyTWitness.comp zipWithAdd_numbered
    (NumberedPolyTWitness.snd (f := fun p : TailStep => p) NumberedPolyTWitness.id')

/-- Sequential signed row merging with the common additive-size fold.
Time, output size and finite label enumeration are retained in the witness. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldRows_numbered :
    NumberedPolyTWitness (fun p : TailInput => p.2.foldl (List.zipWith (·+·)) p.1) := by
  refine NumberedPolyTWitness.foldlAddBound
    (l := fun p : TailInput => p.2) (a := fun p : TailInput => p.1)
    (g := fun (_ : TailInput) acc r => List.zipWith (·+·) acc r)
    (NumberedPolyTWitness.snd (f := fun p : TailInput => p) NumberedPolyTWitness.id')
    (NumberedPolyTWitness.fst (f := fun p : TailInput => p) NumberedPolyTWitness.id')
    tailStep ⟨id, PBWitness.id', ?_⟩
  intro p acc r hr
  have hm := len_le_of_mem hr
  have h := zipWithAdd_len acc r
  rw [len_pair]
  dsimp [id]
  omega

theorem foldRows_poly : PolyT (fun p : TailInput => p.2.foldl (List.zipWith (·+·)) p.1) :=
  foldRows_numbered.witness.toPolyT

#print axioms foldRows_numbered
#print axioms foldRows_poly
end GIR.Complexity.PolyTRows
