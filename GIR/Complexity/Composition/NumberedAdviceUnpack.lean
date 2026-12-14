import GIR.Complexity.Geography.PolyTAdviceUnpack
import GIR.Complexity.Composition.NumberedWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTAdviceUnpack
open Groundwork GIR.Geography
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unpack_numbered {β : Type} [Enc β] :
    NumberedPolyTWitness (fun p : Nat × List β × List Int =>
      unpack p.1 p.2.1.length p.2.2) := by
  let l := fun p : Nat × List β × List Int => p.2.1
  let init := fun p : Nat × List β × List Int => (p.2.2, ([] : Hints))
  let step := fun (p : Nat × List β × List Int) (s : List Int × Hints) (_ : β) =>
    (s.1.drop p.1, s.1.take p.1 :: s.2)
  let hl : NumberedPolyTWitness l := NumberedPolyTWitness.id'.snd.fst
  let ha : NumberedPolyTWitness init := NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.snd (NumberedPolyTWitness.const [])
  let hs : NumberedPolyTWitness (fun p : (Nat × List β × List Int) × (List Int × Hints) × β =>
      step p.1 p.2.1 p.2.2) := by
    unfold step
    exact NumberedPolyTWitness.prodMk (NumberedPolyTWitness.drop NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd.fst.fst)
      (NumberedPolyTWitness.cons' (NumberedPolyTWitness.take NumberedPolyTWitness.id'.fst.fst NumberedPolyTWitness.id'.snd.fst.fst) NumberedPolyTWitness.id'.snd.fst.snd)
  let h : NumberedPolyTWitness (fun p : Nat × List β × List Int =>
      (l p).foldl (step p) (init p)) := by
    refine NumberedPolyTWitness.foldlAddBound hl ha hs ⟨fun _ => 4, PBWitness.const 4, ?_⟩
    rintro p ⟨v,a⟩ b _
    have h1 := len_append (v.take p.1) (v.drop p.1)
    rw [List.take_append_drop] at h1
    simp only [step, len_pair, len_cons]
    omega
  exact h.snd.reverse.congr fun p => by dsimp only [l,step,init]; rw [unpack_fold]; simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def unpack_from_keys_numbered {α β : Type} [Enc α] [Enc β] :
    NumberedPolyTWitness (fun p : List α × List β × List Int =>
      unpack p.1.length p.2.1.length p.2.2) :=
  NumberedPolyTWitness.comp (g := fun p : List α × List β × List Int => (p.1.length,p.2))
    unpack_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.length NumberedPolyTWitness.id'.fst) NumberedPolyTWitness.id'.snd)

end GIR.Complexity.PolyTAdviceUnpack
