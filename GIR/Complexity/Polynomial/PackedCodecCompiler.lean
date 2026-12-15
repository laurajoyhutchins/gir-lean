import GIR.Algebra.PackedCodec
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Polynomial.PolyTDenseConvolution

/-! Compile the existing signed radix codec using the shared numbered
integer operations and additive encoded-length folds. All statements are
total, including malformed digits; allocation is controlled by lists. -/
namespace GIR.Algebra.PackedInteger
open Groundwork NumberedPolyTWitness

private theorem int_len_mono {x y : Int} (h : x.natAbs ≤ y.natAbs) :
    len x ≤ len y := by
  have hn := len_nat_mono h
  rw [len_nat, len_nat] at hn
  rw [len_int, len_int]
  omega

open GIR.Complexity.PolyTDenseConvolution (signedMul_len)

abbrev PackInput := Int × List Int

/-- Horner evaluation uses the existing signed multiplication and addition.
Each step adds at most the encoded base and digit lengths. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldPack_numbered :
    NumberedPolyTWitness (fun p : PackInput => foldPack p.1 p.2) := by
  unfold foldPack
  refine foldl_add (l := fun p : PackInput => p.2.reverse)
    (a := fun _ => (0 : Int))
    (g := fun p acc d => d+p.1*acc)
    (reverse id'.snd) (const 0) (by numbered_fun)
    PBWitness.id' ?_
  intro p acc d hd
  have hm := signedMul_len p.1 acc
  have ha := GIR.AnthropicProbe.signedAdd_len d (p.1*acc)
  have hd' := len_le_of_mem (List.mem_reverse.mp hd)
  rw [len_pair]
  omega

abbrev DivModInput := Int × Nat

/-- The quotient and remainder are derived from the same numbered natural
arithmetic; no separate signed division machine is introduced. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def positiveDivMod_numbered :
    NumberedPolyTWitness (fun p : DivModInput => positiveDivMod p.1 p.2) := by
  unfold positiveDivMod
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def decodeStep_numbered :
    NumberedPolyTWitness (fun p : Nat × Int => decodeStep p.1 p.2) := by
  let arg : Nat × Int → DivModInput := fun p =>
    (p.2 + (p.1+1 : Nat), 2*(p.1+1))
  let ha : NumberedPolyTWitness arg := by unfold arg; numbered_fun
  let qr : NumberedPolyTWitness (fun p : Nat × Int =>
      positiveDivMod (p.2 + (p.1+1 : Nat)) (2*(p.1+1))) :=
    comp (f := fun p : DivModInput => positiveDivMod p.1 p.2) (g := arg)
      positiveDivMod_numbered ha
  unfold decodeStep
  let hid : NumberedPolyTWitness (fun p : Nat × Int => p) := id'
  exact prodMk qr.fst (subZ qr.snd (natCast (NumberedPolyTWitness.add hid.fst (const 1))))

/-- Even for arbitrary signed input, Euclidean division by a positive base
cannot grow the quotient magnitude by more than one. -/
private theorem positiveDivMod_abs (z : Int) (B : Nat) (hB : 0 < B) :
    (positiveDivMod z B).1.natAbs ≤ z.natAbs+1 ∧
      (positiveDivMod z B).2.natAbs ≤ B := by
  let q := z.natAbs / B
  let r := z.natAbs % B
  have hq : q ≤ z.natAbs := Nat.div_le_self _ _
  have hr : r < B := Nat.mod_lt _ hB
  by_cases hz : z < 0
  · by_cases he : r = 0
    · simp only [positiveDivMod, ← show q = z.natAbs / B from rfl,
        ← show r = z.natAbs % B from rfl, hz, he, ite_true, Int.sub_zero,
        Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero]
      omega
    · have h := Int.natAbs_sub_le (-(q : Int)) 1
      rw [Int.natAbs_neg, Int.natAbs_natCast] at h
      have hb : (r : Int) ≤ (B : Int) := by exact_mod_cast Nat.le_of_lt hr
      have hs := Int.natAbs_sub_of_nonneg_of_le (Int.natCast_nonneg r) hb
      rw [Int.natAbs_natCast, Int.natAbs_natCast] at hs
      simp only [positiveDivMod, ← show q = z.natAbs / B from rfl,
        ← show r = z.natAbs % B from rfl, hz, he, ite_true, ite_false,
        hs]
      change (-(q : Int)-1).natAbs ≤ z.natAbs+1 ∧ _
      change _ ≤ q + 1 at h
      omega
  · simp only [positiveDivMod, ← show q = z.natAbs / B from rfl,
      ← show r = z.natAbs % B from rfl, hz, ite_false,
      Int.natAbs_natCast]
    omega

/-- The exact encoding overhead is derived from the encoded constants. -/
def decodeCharge (n : Nat) : Nat :=
  3*n + (3*len (0 : Int) + 4*len (1 : Int) + len (2 : Int))

/-- Centered extraction has additive encoded-size growth. This bound
charges the base length, not the value of the base or the slot count. -/
theorem decodeStep_len (h : Nat) (z : Int) :
    len (decodeStep h z).1 + len (decodeStep h z).2 ≤
      len z + decodeCharge (len h) := by
  let a : Int := (h+1 : Nat)
  let B : Nat := 2*(h+1)
  let u := z+a
  let qr := positiveDivMod u B
  have hab := positiveDivMod_abs u B (by dsimp [B]; omega)
  have hq : len qr.1 ≤ len (Int.ofNat (u.natAbs+1)) :=
    int_len_mono (by change qr.1.natAbs ≤ u.natAbs+1; exact hab.1)
  have hr : len qr.2 ≤ len (Int.ofNat B) :=
    int_len_mono (by change qr.2.natAbs ≤ B; exact hab.2)
  have hu : len u ≤ len z + len a := GIR.AnthropicProbe.signedAdd_len z a
  have hqa := GIR.AnthropicProbe.signedAdd_len (Int.ofNat u.natAbs) 1
  have hd := GIR.AnthropicProbe.signedAdd_len qr.2 (-a)
  have ha := GIR.AnthropicProbe.signedAdd_len (Int.ofNat h) 1
  have hb := signedMul_len 2 a
  have hcast : len (Int.ofNat h) ≤ len h + len (0 : Int) := by
    rw [len_int, len_nat, len_int]
    simp
  have hsame : len (Int.ofNat u.natAbs) = len u := by rw [len_int, len_int]; rfl
  have hneg : len (-a) = len a := by simp [len_int]
  have ha' : len a ≤ len (Int.ofNat h) + len (1 : Int) := by
    simpa [a, Nat.cast_add] using ha
  have hb' : len (Int.ofNat B) ≤ len (2 : Int)+len a := by
    simpa [B, a, Nat.cast_mul] using hb
  have hq' : len qr.1 ≤ len u + len (1 : Int) := by
    have hqa' : len (Int.ofNat (u.natAbs+1)) ≤ len u+len (1 : Int) := by
      change len (Int.ofNat u.natAbs + 1) ≤ _
      rw [← hsame]
      exact hqa
    exact hq.trans hqa'
  change len qr.1 + len (qr.2-a) ≤ _
  rw [sub_eq_add_neg]
  rw [hneg] at hd
  unfold decodeCharge
  omega

abbrev UnpackInput := Nat × List Bool × Int
abbrev UnpackState := Int × List Int

/-- The list of supplied slots is the loop counter. Each decoder step
charges only an additive function of the original encoded input. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldUnpack_numbered :
    NumberedPolyTWitness (fun p : UnpackInput => foldUnpack p.1 p.2.1 p.2.2) := by
  let step : NumberedPolyTWitness (fun p : UnpackInput × UnpackState × Bool =>
      let t := decodeStep p.1.1 p.2.1.1
      (t.1,t.2::p.2.1.2)) := by
    let hid : NumberedPolyTWitness (fun p : UnpackInput × UnpackState × Bool => p) := id'
    let t := comp (f := fun p : Nat × Int => decodeStep p.1 p.2)
      (g := fun p : UnpackInput × UnpackState × Bool => (p.1.1,p.2.1.1))
      decodeStep_numbered (prodMk hid.fst.fst hid.snd.fst.fst)
    exact prodMk t.fst (cons' t.snd hid.snd.fst.snd)
  let w : NumberedPolyTWitness (fun p : UnpackInput =>
      p.2.1.foldl (fun (s : UnpackState) _ =>
        let t := decodeStep p.1 s.1
        (t.1,t.2::s.2)) (p.2.2,[])) := by
    refine foldl_add (l := fun p : UnpackInput => p.2.1)
      (a := fun p : UnpackInput => (p.2.2,([] : List Int)))
      (g := fun p s (_ : Bool) => let t := decodeStep p.1 s.1; (t.1,t.2::s.2))
      id'.snd.fst (prodMk id'.snd.snd (const [])) step
      (((PBWitness.const 3).mul PBWitness.id').add
        (PBWitness.const (3*len (0 : Int) + 4*len (1 : Int) + len (2 : Int)+2))) ?_
    intro p s b hb
    have hd := decodeStep_len p.1 s.1
    have hs : len s = len s.1 + len s.2 + 2 := len_pair s.1 s.2
    have hp : len p.1 ≤ len p := by
      have he : len p = len p.1 + len p.2 + 2 := len_pair p.1 p.2
      omega
    simp only [len_pair, len_cons]
    unfold decodeCharge at hd
    omega
  exact reverse w.snd

abbrev PackedProductInput := Nat × List Bool × List Int × List Int

/-- The complete packed product uses two Horner evaluations, one existing
signed multiplication, and one bounded centered digit scan. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldPackedProduct_numbered :
    NumberedPolyTWitness (fun p : PackedProductInput =>
      foldPackedProduct p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let base : NumberedPolyTWitness (fun p : PackedProductInput => 2*((p.1+1 : Nat):Int)) :=
    by numbered_fun
  let hid : NumberedPolyTWitness (fun p : PackedProductInput => p) := id'
  let x := comp (f := fun p : PackInput => foldPack p.1 p.2)
    (g := fun p : PackedProductInput => (2*((p.1+1 : Nat):Int),p.2.2.1))
    foldPack_numbered (prodMk base hid.snd.snd.fst)
  let y := comp (f := fun p : PackInput => foldPack p.1 p.2)
    (g := fun p : PackedProductInput => (2*((p.1+1 : Nat):Int),p.2.2.2))
    foldPack_numbered (prodMk base hid.snd.snd.snd)
  unfold foldPackedProduct
  exact comp (f := fun p : UnpackInput => foldUnpack p.1 p.2.1 p.2.2)
    (g := fun p : PackedProductInput =>
      (p.1,p.2.1,foldPack (2*((p.1+1 : Nat):Int)) p.2.2.1 *
        foldPack (2*((p.1+1 : Nat):Int)) p.2.2.2))
    foldUnpack_numbered (prodMk hid.fst (prodMk hid.snd.fst (mulZ x y)))

#print axioms foldPack_numbered
#print axioms decodeStep_len
#print axioms foldUnpack_numbered
#print axioms foldPackedProduct_numbered
end GIR.Algebra.PackedInteger
