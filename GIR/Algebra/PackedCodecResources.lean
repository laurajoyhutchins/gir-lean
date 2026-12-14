import GIR.Algebra.PackedCodec
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIRSignedFold

/-! Numbered certificates for the existing signed radix codec. Reuse the
compiler's binary arithmetic and one quotient/remainder fold. Packing
and decoding are bounded by the input digit and slot lists, respectively.
The supplied half-base is already an encoded integer; no arbitrary binary
exponent is expanded into a unary allocation. -/
namespace GIR.Algebra.PackedInteger
open Groundwork
open NumberedPolyTWitness

abbrev DivInput := Int × Nat
abbrev DivResult := DivInput × (Nat × Nat)

/-- Share one binary natural division fragment, then perform the existing
Euclidean signed correction on the resulting quotient/remainder pair. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def positiveDivMod_numbered :
    NumberedPolyTWitness (fun p : DivInput => positiveDivMod p.1 p.2) := by
  let qr : NumberedPolyTWitness (fun p : DivInput =>
      (p.1.natAbs / p.2, p.1.natAbs % p.2)) :=
    divModPair (natAbs id'.fst) id'.snd
  let finish : NumberedPolyTWitness (fun p : DivResult =>
      if p.1.1 < 0 then
        (-(p.2.1 : Int) - (if p.2.2 = 0 then 0 else 1),
          if p.2.2 = 0 then 0 else (p.1.2 : Int) - p.2.2)
      else ((p.2.1 : Int), (p.2.2 : Int))) := by numbered_fun
  exact comp finish (prodMk id' qr)

abbrev DecodeInput := Nat × Int

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def decodeStep_numbered :
    NumberedPolyTWitness (fun p : DecodeInput => decodeStep p.1 p.2) := by
  let qr : NumberedPolyTWitness (fun p : DecodeInput =>
      positiveDivMod (p.2 + (p.1+1 : Nat)) (2*(p.1+1))) :=
    comp positiveDivMod_numbered (by numbered_fun)
  let finish : NumberedPolyTWitness (fun p : Nat × (Int × Int) =>
      (p.2.1, p.2.2 - (p.1+1 : Nat))) := by numbered_fun
  exact comp finish (prodMk id'.fst qr)

private theorem signedMul_len (x y : Int) :
    len (x*y) ≤ len x + len y := by
  have h : Nat.size (x.natAbs*y.natAbs) ≤
      Nat.size x.natAbs + Nat.size y.natAbs := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
  rw [len_int, Int.natAbs_mul, len_int, len_int]
  omega

abbrev PackInput := Int × List Int
abbrev PackStep := PackInput × Int × Int

/-- Horner step size grows additively in the encoded base and digit,
not by a fresh polynomial of the preceding accumulator size. -/
private theorem packStep_len (B z d : Int) :
    len (d+B*z) ≤ len z + (len B + len d) := by
  have h := GIR.AnthropicProbe.signedAdd_len d (B*z)
  have hm := signedMul_len B z
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldPack_numbered :
    NumberedPolyTWitness (fun p : PackInput => foldPack p.1 p.2) := by
  unfold foldPack
  let step : NumberedPolyTWitness (fun p : PackStep =>
      p.2.2 + p.1.1*p.2.1) := by numbered_fun
  refine foldlAddBound (l := fun p : PackInput => p.2.reverse)
    (a := fun _ : PackInput => (0:Int))
    (g := fun p z d => d+p.1*z)
    (reverse id'.snd) (const 0) step ⟨id,PBWitness.id',?_⟩
  intro p z d hd
  have hd' : d ∈ p.2 := by simpa using hd
  have hl := len_le_of_mem hd'
  have h := packStep_len p.1 z d
  rw [len_pair]
  dsimp [id]
  omega

private theorem signedLen_mono {x y : Int} (h : x.natAbs ≤ y.natAbs) :
    len x ≤ len y := by
  have hs := Nat.size_le_size h
  rw [len_int, len_int]
  omega

private theorem absCast_len (z : Int) : len (z.natAbs : Int) = len z := by
  simp [len_int]

/-- Even a negative quotient can add at most one to the unsigned
magnitude quotient; the bound is valid for every encoded numerator. -/
private theorem positiveDivMod_quotient_abs (z : Int) (B : Nat) :
    (positiveDivMod z B).1.natAbs ≤ z.natAbs+1 := by
  have hq := Nat.div_le_self z.natAbs B
  unfold positiveDivMod
  dsimp only
  split
  · split_ifs <;> omega
  · simp
    omega

private theorem decodeQuotient_len (h : Nat) (z : Int) :
    len (decodeStep h z).1 ≤ len z + len ((h+1 : Nat) : Int) + len (1:Int) := by
  let t : Int := z + (h+1 : Nat)
  have ha := positiveDivMod_quotient_abs t (2*(h+1))
  have hn : (decodeStep h z).1.natAbs ≤
      ((t.natAbs : Int)+1).natAbs := by
    change (positiveDivMod t (2*(h+1))).1.natAbs ≤ _
    have he : ((t.natAbs : Int)+1).natAbs = t.natAbs+1 := by omega
    rwa [he]
  have h1 := signedLen_mono hn
  have h2 := GIR.AnthropicProbe.signedAdd_len (t.natAbs : Int) 1
  rw [absCast_len] at h2
  have h3 := GIR.AnthropicProbe.signedAdd_len z ((h+1 : Nat) : Int)
  change len t ≤ _ at h3
  omega

private theorem decodeDigit_len (h : Nat) (z : Int) :
    len (decodeStep h z).2 ≤ len ((h+1 : Nat) : Int) := by
  rw [decodeStep_eq]
  apply signedLen_mono
  unfold digit
  let H : Int := (h+1 : Nat)
  have hp : 0 < 2*H := by dsimp [H]; omega
  have hl := Int.emod_nonneg (z+H) (by omega : 2*H ≠ 0)
  have hu := Int.emod_lt_of_pos (z+H) hp
  change ((z+H) % (2*H)-H).natAbs ≤ H.natAbs
  omega

abbrev UnpackInput := Nat × List Bool × Int
abbrev DecodeState := Int × List Int
abbrev UnpackStep := UnpackInput × DecodeState × Bool

/-- One decode round charges the encoded half-base and a constant.
The number of rounds is exactly the supplied physical slot count. -/
private theorem decodeRound_len (h : Nat) (s : DecodeState) :
    len ((decodeStep h s.1).1,(decodeStep h s.1).2::s.2) ≤
      len s + 2*len ((h+1 : Nat) : Int) + len (1:Int) + 2 := by
  have hq := decodeQuotient_len h s.1
  have hd := decodeDigit_len h s.1
  simp only [len_pair,len_cons]
  omega

private theorem halfBase_len (h : Nat) :
    len ((h+1 : Nat) : Int) ≤ len h + 20 := by
  have ha := GIR.AnthropicProbe.signedAdd_len (h : Int) 1
  have he : ((h+1 : Nat) : Int) = (h : Int)+1 := by simp
  rw [he]
  have hl : len (h : Int) ≤ len h + 3 := by
    simp only [len_int,len_nat,Int.natAbs_ofNat]
    omega
  have h1 : len (1:Int) ≤ 17 := by decide
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldUnpack_numbered :
    NumberedPolyTWitness (fun p : UnpackInput => foldUnpack p.1 p.2.1 p.2.2) := by
  let qr : NumberedPolyTWitness (fun p : UnpackStep => decodeStep p.1.1 p.2.1.1) :=
    comp decodeStep_numbered (by numbered_fun)
  let step : NumberedPolyTWitness (fun p : UnpackStep =>
      let t := decodeStep p.1.1 p.2.1.1
      (t.1,t.2::p.2.1.2)) :=
    comp (show NumberedPolyTWitness (fun p : List Int × (Int × Int) =>
      (p.2.1,p.2.2::p.1)) by numbered_fun)
      (prodMk id'.snd.fst.snd qr)
  let w : NumberedPolyTWitness (fun p : UnpackInput =>
      p.2.1.foldl (fun (s : DecodeState) _ =>
        let t := decodeStep p.1 s.1
        (t.1,t.2::s.2)) (p.2.2,[])) := by
    refine foldlAddBound (l := fun p : UnpackInput => p.2.1)
      (a := fun p : UnpackInput => (p.2.2,([] : List Int)))
      (g := fun p s (_ : Bool) => let t := decodeStep p.1 s.1; (t.1,t.2::s.2))
      id'.snd.fst (prodMk id'.snd.snd (const [])) step
      ⟨fun n => 2*n+64,
        ((PBWitness.const 2).mul PBWitness.id').add (PBWitness.const 64),?_⟩
    intro p s _ _
    have hr := decodeRound_len p.1 s
    have hh := halfBase_len p.1
    have h1 : len (1:Int) ≤ 17 := by decide
    rw [len_pair]
    omega
  exact reverse w.snd

abbrev PackedProductInput := Nat × List Bool × List Int × List Int

/-- The two Horner folds, one numbered signed multiplication, and one
bounded slot decoder. This is the same foldPackedProduct as the codec. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def foldPackedProduct_numbered :
    NumberedPolyTWitness (fun p : PackedProductInput =>
      foldPackedProduct p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let left : NumberedPolyTWitness (fun p : PackedProductInput =>
      foldPack (2*((p.1+1 : Nat):Int)) p.2.2.1) :=
    comp foldPack_numbered (by numbered_fun)
  let right : NumberedPolyTWitness (fun p : PackedProductInput =>
      foldPack (2*((p.1+1 : Nat):Int)) p.2.2.2) :=
    comp foldPack_numbered (by numbered_fun)
  exact comp foldUnpack_numbered (prodMk id'.fst
    (prodMk id'.snd.fst (mulZ left right)))

#print axioms positiveDivMod_numbered
#print axioms decodeStep_numbered
#print axioms foldPack_numbered
#print axioms foldUnpack_numbered
#print axioms foldPackedProduct_numbered

end GIR.Algebra.PackedInteger
