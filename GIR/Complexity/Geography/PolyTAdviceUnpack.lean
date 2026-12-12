import GIR.Geography.PreparedView
import ToTuring.Lib.List2

/-! Compile the actual advice decoder. The number of blocks is carried
by the existing block list, not an unrestricted binary counter. No change
to the executable decoder, and no admission or exactness assumption. -/
namespace GIR.Complexity.PolyTAdviceUnpack

open Groundwork GIR.Geography

private theorem unpack_fold {β : Type} (width : Nat) (blocks : List β)
    (xs : List Int) (acc : Hints) :
    (blocks.foldl (fun (s : List Int × Hints) _ =>
      (s.1.drop width, s.1.take width :: s.2)) (xs,acc)).2 =
      (unpack width blocks.length xs).reverse ++ acc := by
  induction blocks generalizing xs acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.length_cons, unpack,
      List.reverse_cons, List.append_assoc]
    rfl

/-- One polynomial fragment for every shape and every flat vector, even
zero width, empty blocks and vectors shorter than the requested shape.
The actual block list provides the iteration bound. -/
theorem unpack_poly {β : Type} [Enc β] :
    PolyT (fun p : Nat × List β × List Int =>
      unpack p.1 p.2.1.length p.2.2) := by
  let l := fun p : Nat × List β × List Int => p.2.1
  let init := fun p : Nat × List β × List Int => (p.2.2, ([] : Hints))
  let step := fun (p : Nat × List β × List Int) (s : List Int × Hints) (_ : β) =>
    (s.1.drop p.1, s.1.take p.1 :: s.2)
  have hl : PolyT l := PolyT.id'.snd.fst
  have ha : PolyT init := PolyT.prodMk PolyT.id'.snd.snd (PolyT.const [])
  have hs : PolyT (fun p : (Nat × List β × List Int) × (List Int × Hints) × β =>
      step p.1 p.2.1 p.2.2) := by
    unfold step
    exact PolyT.prodMk (PolyT.drop PolyT.id'.fst.fst PolyT.id'.snd.fst.fst)
      (PolyT.cons' (PolyT.take PolyT.id'.fst.fst PolyT.id'.snd.fst.fst) PolyT.id'.snd.fst.snd)
  have h : PolyT (fun p : Nat × List β × List Int =>
      (l p).foldl (step p) (init p)) := by
    refine PolyT.foldl_add hl ha hs ⟨fun _ => 4, PB.const 4, ?_⟩
    rintro p ⟨v,a⟩ b _
    have h1 := len_append (v.take p.1) (v.drop p.1)
    rw [List.take_append_drop] at h1
    simp only [step, len_pair, len_cons]
    omega
  exact h.snd.reverse.congr fun p => by dsimp only [l,step,init]; rw [unpack_fold]; simp

/-- The width is obtained from the actual key list. The caller can use
its existing key and block values; no materialized dummy list or extra
advice preprocessing is required. -/
theorem unpack_from_keys_poly {α β : Type} [Enc α] [Enc β] :
    PolyT (fun p : List α × List β × List Int =>
      unpack p.1.length p.2.1.length p.2.2) :=
  PolyT.comp (g := fun p : List α × List β × List Int => (p.1.length,p.2))
    unpack_poly (PolyT.prodMk (PolyT.length PolyT.id'.fst) PolyT.id'.snd)

#print axioms unpack_fold
#print axioms unpack_poly
#print axioms unpack_from_keys_poly
end GIR.Complexity.PolyTAdviceUnpack
