import GIRSignedFold

namespace GIR.Complexity.PolyTRows
open Groundwork
abbrev Rows := List Int × List Int
abbrev RowEntry := Rows × (Int × Int)
set_option maxHeartbeats 600000

private theorem zipped : PolyT (fun p : Rows => p.1.zip p.2) :=
  PolyT.zip (l := fun p : Rows => p.1) (l' := fun p : Rows => p.2)
    (PolyT.fst (f := fun p : Rows => p) PolyT.id')
    (PolyT.snd (f := fun p : Rows => p) PolyT.id')

private theorem entryAdd : PolyT (fun p : RowEntry => p.2.1 + p.2.2) :=
  PolyT.addZ (f := fun p : RowEntry => p.2.1) (g := fun p : RowEntry => p.2.2)
    (PolyT.fst (f := fun p : RowEntry => p.2) (PolyT.snd (f := fun p : RowEntry => p) PolyT.id'))
    (PolyT.snd (f := fun p : RowEntry => p.2) (PolyT.snd (f := fun p : RowEntry => p) PolyT.id'))

/-- Sequential signed row addition, shared with the guarded block reduction. -/
theorem zipWithAdd_poly : PolyT (fun p : Rows => List.zipWith (·+·) p.1 p.2) := by
  have h : PolyT (fun p : Rows => (p.1.zip p.2).map (fun q : Int × Int => q.1+q.2)) :=
    PolyT.map (f := fun (_ : Rows) (q : Int × Int) => q.1+q.2)
      (l := fun p : Rows => p.1.zip p.2) entryAdd zipped
  exact h.congr (fun p => List.map_zip_eq_zipWith)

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

private theorem tailStep : PolyT (fun p : TailStep => List.zipWith (·+·) p.2.1 p.2.2) :=
  PolyT.comp (f := fun p : Rows => List.zipWith (·+·) p.1 p.2)
    (g := fun p : TailStep => p.2) zipWithAdd_poly
    (PolyT.snd (f := fun p : TailStep => p) PolyT.id')

/-- Sequential merging of signed rows, with a checked fold prefix bound. -/
theorem foldRows_poly : PolyT (fun p : TailInput => p.2.foldl (List.zipWith (·+·)) p.1) := by
  refine PolyT.foldl_add (l := fun p : TailInput => p.2) (a := fun p : TailInput => p.1)
    (g := fun (_ : TailInput) acc r => List.zipWith (·+·) acc r)
    (PolyT.snd (f := fun p : TailInput => p) PolyT.id')
    (PolyT.fst (f := fun p : TailInput => p) PolyT.id') tailStep ⟨id, PB.id', ?_⟩
  intro p acc r hr
  have hm := len_le_of_mem hr
  have h := zipWithAdd_len acc r
  rw [len_pair]
  dsimp [id]
  omega

#print axioms foldRows_poly
end GIR.Complexity.PolyTRows
