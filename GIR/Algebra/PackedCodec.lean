import GIR.Algebra.PackedBinary

/-! Compiler-facing signed radix operations. The base and digit allocation
are explicit inputs; no exponential allocation from binary dimensions is
hidden in the arithmetic primitive. -/
namespace GIR.Algebra.PackedInteger

def positiveDivMod (z : Int) (B : Nat) : Int × Int :=
  let q := z.natAbs / B
  let r := z.natAbs % B
  if z < 0 then
    (-(q : Int) - (if r = 0 then 0 else 1), if r = 0 then 0 else (B : Int) - r)
  else (q,r)

theorem positiveDivMod_eq (z : Int) (B : Nat) (hB : 0 < B) :
    positiveDivMod z B = (z / (B : Int), z % (B : Int)) := by
  have hr := Nat.mod_lt z.natAbs hB
  have hn := Nat.mod_add_div z.natAbs B
  have he : (z.natAbs % B : Nat) + B * (z.natAbs / B) = z.natAbs := hn
  have hi : ((z.natAbs % B : Nat) : Int) + (B : Int) * ((z.natAbs / B : Nat) : Int) = (z.natAbs : Int) := by
    exact_mod_cast he
  have hb : (0 : Int) < B := by omega
  unfold positiveDivMod
  split
  · rename_i hz
    dsimp only
    by_cases h : z.natAbs % B = 0
    · have he' := (Int.ediv_emod_unique (a:=z) (b:=(B:Int)) (r:=0) (q:= -((z.natAbs / B : Nat) : Int)) hb).2 (by
        rw [Int.mul_neg]; simp only [Int.zero_add]; omega)
      simp [h, he'.1, he'.2]
    · have he' := (Int.ediv_emod_unique (a:=z) (b:=(B:Int))
        (r:=(B:Int) - (z.natAbs % B : Nat)) (q:= -((z.natAbs / B : Nat) : Int)-1) hb).2 (by
          rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega)
      simp [h, he'.1, he'.2]
  · rename_i hz
    have he' := (Int.ediv_emod_unique (a:=z) (b:=(B:Int))
      (r:=(z.natAbs % B : Nat)) (q:=(z.natAbs / B : Nat)) hb).2 (by omega)
    simp [he'.1, he'.2]

/-- Reverse Horner evaluation uses only signed addition and multiplication. -/
def foldPack (B : Int) (ds : List Int) : Int :=
  ds.reverse.foldl (fun acc d => d+B*acc) 0

theorem foldPack_eq (B : Int) (ds : List Int) : foldPack B ds = pack B ds := by
  unfold foldPack
  rw [List.foldl_reverse]
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons, pack, ih]

/-- One centered digit, with positive half-base `h+1` even on malformed inputs. -/
def decodeStep (h : Nat) (z : Int) : Int × Int :=
  let qr := positiveDivMod (z + (h+1 : Nat)) (2*(h+1))
  (qr.1, qr.2 - (h+1 : Nat))

theorem decodeStep_eq (h : Nat) (z : Int) :
    decodeStep h z = ((z + (h+1 : Nat))/(2*((h+1 : Nat):Int)), digit (h+1 : Nat) z) := by
  unfold decodeStep digit
  rw [positiveDivMod_eq _ _ (by omega)]
  simp

/-- Explicit slots, not a binary-encoded length, control output allocation. -/
def foldUnpack (h : Nat) (slots : List Bool) (z : Int) : List Int :=
  (slots.foldl (fun (s : Int × List Int) _ =>
    let t := decodeStep h s.1
    (t.1,t.2::s.2)) (z,[])).2.reverse

private theorem foldUnpack_aux (h : Nat) (slots : List Bool) (z : Int) (acc : List Int) :
    (slots.foldl (fun (s : Int × List Int) _ =>
      let t := decodeStep h s.1
      (t.1,t.2::s.2)) (z,acc)).2.reverse = acc.reverse ++ unpack (h+1 : Nat) slots.length z := by
  induction slots generalizing z acc with
  | nil => simp [unpack]
  | cons s ss ih =>
    rw [List.foldl_cons, decodeStep_eq]
    simp only [List.length_cons, unpack, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem foldUnpack_eq (h : Nat) (slots : List Bool) (z : Int) :
    foldUnpack h slots z = unpack (h+1 : Nat) slots.length z := by
  unfold foldUnpack
  rw [foldUnpack_aux]; rfl

/-- Exactly one signed multiplication, followed by a bounded digit scan. -/
def foldPackedProduct (h : Nat) (slots : List Bool) (xs ys : List Int) : List Int :=
  foldUnpack h slots (foldPack (2*((h+1 : Nat):Int)) xs * foldPack (2*((h+1 : Nat):Int)) ys)

theorem foldPackedProduct_eq (h : Nat) (slots : List Bool) (xs ys : List Int) :
    foldPackedProduct h slots xs ys =
      packedProduct (h+1 : Nat) slots.length (pack (2*((h+1 : Nat):Int)) xs) (pack (2*((h+1 : Nat):Int)) ys) := by
  simp [foldPackedProduct, foldPack_eq, foldUnpack_eq, packedProduct]

#print axioms foldPackedProduct_eq
end GIR.Algebra.PackedInteger
