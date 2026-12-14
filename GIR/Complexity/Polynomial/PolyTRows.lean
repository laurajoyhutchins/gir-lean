import ToTuring.Lib.Int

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
end GIR.Complexity.PolyTRows
