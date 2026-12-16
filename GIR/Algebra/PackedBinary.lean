import GIR.Algebra.PackedInteger

/-! Balanced power-of-two signed digit codec. The original arithmetic codec
is the specification, not an additional production backend. -/
namespace GIR.Algebra.PackedInteger

private theorem pack_append (B : Int) (xs ys : List Int) :
    pack B (xs ++ ys) = pack B xs + B^xs.length * pack B ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.cons_append, pack, ih, List.length_cons, Int.pow_succ', Int.mul_add, Int.mul_assoc, Int.add_assoc]

/-- Balanced packing: each join shifts by the low block's bit length. -/
def binaryPack (bits : Nat) (ds : List Int) : Int :=
  if _h : ds.length ≤ 1 then ds.headD 0
  else
    let k := ds.length / 2
    binaryPack bits (ds.take k) + (binaryPack bits (ds.drop k) <<< (bits*k))
termination_by ds.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem binaryPack_eq (bits : Nat) (ds : List Int) :
    binaryPack bits ds = pack (2^bits) ds := by
  rw [binaryPack]
  split
  · rename_i h
    cases ds with
    | nil => rfl
    | cons x xs =>
      have hx : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys => simp at h
      subst xs
      simp [pack]
  · rename_i h
    let k := ds.length / 2
    have hk : k ≤ ds.length := by dsimp [k]; omega
    have ht : (ds.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk]
    change binaryPack bits (ds.take k) + (binaryPack bits (ds.drop k) <<< (bits*k)) = _
    rw [binaryPack_eq bits (ds.take k), binaryPack_eq bits (ds.drop k)]
    rw [Int.shiftLeft_eq, Int.pow_mul]
    rw [Int.mul_comm (pack _ (ds.drop k))]
    calc
      _ = pack (2^bits) (ds.take k ++ ds.drop k) := by rw [pack_append, ht]
      _ = _ := by rw [List.take_append_drop]
termination_by ds.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Unsigned digit specification, including negative input with Euclidean
remainders (only the retained low digits are observed). -/
def unsignedDigits (B : Int) : Nat → Int → List Int
  | 0, _ => []
  | n+1, z => z % B :: unsignedDigits B n (z / B)

private theorem unsignedDigits_periodic (B : Int) (hB : 0 < B) (n : Nat) (z q : Int) :
    unsignedDigits B n (z + B^n*q) = unsignedDigits B n z := by
  induction n generalizing z q with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ', Int.mul_assoc]
    simp only [unsignedDigits, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega : B ≠ 0)]
    rw [ih]

private theorem unsignedDigits_low (B : Int) (hB : 0 < B) (n : Nat) (z : Int) :
    unsignedDigits B n (z % B^n) = unsignedDigits B n z := by
  conv => rhs; rw [← Int.emod_add_mul_ediv z (B^n)]
  exact (unsignedDigits_periodic B hB n _ _).symm

private theorem unsignedDigits_append (B : Int) (hB : 0 < B) (n m : Nat) (z : Int) :
    unsignedDigits B (n+m) z = unsignedDigits B n z ++ unsignedDigits B m (z / B^n) := by
  induction n generalizing z with
  | zero => simp [unsignedDigits]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [unsignedDigits, List.cons_append, List.cons.injEq, true_and]
    rw [ih, Int.ediv_ediv, Int.pow_succ']
    simp [show ¬ B < 0 by omega]

/-- Extract a low power-of-two block. The mask uses the magnitude of the
integer, including the two's-complement interpretation of negatives. -/
def lowBits (z : Int) (bits : Nat) : Int :=
  match z with
  | .ofNat n => Int.ofNat (n &&& ((1 : Nat) <<< bits)-1)
  | .negSucc n => Int.ofNat ((((1 : Nat) <<< bits)-1) - (n &&& (((1 : Nat) <<< bits)-1)))

theorem lowBits_eq (z : Int) (bits : Nat) : lowBits z bits = z % (2^bits) := by
  cases z with
  | ofNat n =>
    simp [lowBits, Nat.shiftLeft_eq]
  | negSucc n =>
    simp only [lowBits, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hp := Nat.two_pow_pos bits
    have hm := Nat.mod_lt n hp
    have hle : n % 2^bits ≤ 2^bits-1 := by omega
    change ((2^bits-1-n%2^bits : Nat) : Int) = _
    rw [Int.natCast_sub hle, Int.natCast_sub (by omega : 1 ≤ 2^bits), Int.natCast_pow, Int.natCast_emod, Int.natCast_pow]
    change (2:Int)^bits - 1 - (n:Int) % 2^bits = _
    have hb : (0:Int) < 2^bits := Int.pow_pos (by decide)
    have hmn : (0:Int) ≤ (n:Int) % (2^bits) := Int.emod_nonneg _ (by omega)
    have hml := Int.emod_lt_of_pos (n:Int) hb
    have he : Int.negSucc n = (2^bits-1-(n:Int) % (2^bits)) + (2^bits)*(-((n:Int)/(2^bits))-1) := by
      have hd := Int.emod_add_mul_ediv (n:Int) (2^bits)
      simp only [Int.mul_sub, Int.mul_neg, Int.mul_one]
      omega
    have hr : (2^bits-1-(n:Int) % 2^bits) % 2^bits = 2^bits-1-(n:Int) % 2^bits :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [he, Int.add_mul_emod_self_left, hr]

/-- Balanced unsigned decoding with masks and right shifts. No repeated
full-length division; each recursive branch receives its own block. -/
def binaryUnsigned (bits : Nat) (n : Nat) (z : Int) : List Int :=
  if n = 0 then [] else if n = 1 then [lowBits z bits] else
    let k := n/2
    binaryUnsigned bits k (lowBits z (bits*k)) ++
      binaryUnsigned bits (n-k) (z >>> (bits*k))
termination_by n
decreasing_by all_goals omega

theorem binaryUnsigned_eq (bits n : Nat) (z : Int) :
    binaryUnsigned bits n z = unsignedDigits (2^bits) n z := by
  rw [binaryUnsigned]
  split
  · rename_i h; subst n; rfl
  split
  · rename_i h; subst n; simp [unsignedDigits, lowBits_eq]
  · let k := n/2
    have hk : k+(n-k) = n := by dsimp [k]; omega
    have hp : (0:Int) < 2^bits := Int.pow_pos (by decide)
    change binaryUnsigned bits k (lowBits z (bits*k)) ++ binaryUnsigned bits (n-k) (z >>> (bits*k)) = _
    rw [binaryUnsigned_eq bits k, binaryUnsigned_eq bits (n-k), lowBits_eq, Int.shiftRight_eq_div_pow, Int.natCast_pow]
    rw [Int.pow_mul, unsignedDigits_low _ hp, Int.pow_mul]
    rw [show (↑(2 : Nat) : Int) = 2 from rfl]
    exact (by simpa only [hk] using (unsignedDigits_append (2^bits) hp k (n-k) z).symm)
termination_by n
decreasing_by all_goals omega

/-- Bias each retained signed digit by H; high digits are irrelevant. -/
private theorem unsignedDigits_bias (H : Int) (hH : 0 < H) (n : Nat) (z : Int) :
    (unsignedDigits (2*H) n (z+pack (2*H) (List.replicate n H))).map (·-H) = unpack H n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, pack, unsignedDigits, unpack, List.map_cons]
    rw [show z+(H+2*H*pack (2*H) (List.replicate n H)) = (z+H)+2*H*pack (2*H) (List.replicate n H) by omega]
    rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega : 2*H ≠ 0), ih]
    rfl

/-- The repeated bias word is built by doubling, without a list of digits. -/
def binaryBias (b n : Nat) : Int :=
  if n = 0 then 0 else
    let k := n/2
    let t := binaryBias b k
    let s := t + (t <<< ((b+1)*k))
    if n % 2 = 0 then s else s + ((2:Int)^b <<< ((b+1)*(2*k)))
termination_by n
decreasing_by omega

private theorem replicate_append (n m : Nat) (H : Int) :
    List.replicate n H ++ List.replicate m H = List.replicate (n+m) H := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem binaryBias_eq (b n : Nat) :
    binaryBias b n = pack (2^(b+1)) (List.replicate n (2^b)) := by
  rw [binaryBias]
  split
  · rename_i h; subst n; rfl
  · rename_i hn
    let k := n/2
    let H : Int := 2^b
    let B : Int := 2^(b+1)
    let t := binaryBias b k
    change (if n%2=0 then t+(t <<< ((b+1)*k)) else
        t+(t <<< ((b+1)*k))+(H <<< ((b+1)*(2*k)))) = pack B (List.replicate n H)
    have ht : t = pack B (List.replicate k H) := binaryBias_eq b k
    have hs : t+(t <<< ((b+1)*k)) = pack B (List.replicate (2*k) H) := by
      rw [ht, Int.shiftLeft_eq, Int.pow_mul]
      have hkk : k+k=2*k := by omega
      rw [← hkk, ← replicate_append, pack_append, List.length_replicate]
      dsimp [B]
      rw [Int.mul_comm (pack _ (List.replicate k H))]
    rw [hs]
    split
    · rename_i h; have he : n=2*k := by dsimp [k]; omega
      rw [← he]
    · rename_i h; have he : n=2*k+1 := by dsimp [k]; omega
      rw [he, ← replicate_append, pack_append, List.length_replicate, Int.shiftLeft_eq, Int.pow_mul]
      simp [pack, B, Int.mul_comm]
termination_by n
decreasing_by omega

/-- A width of b+1 bits gives centered digits [-2^b,2^b). -/
def binaryUnpack (b n : Nat) (z : Int) : List Int :=
  let H : Int := 2^b
  (binaryUnsigned (b+1) n (z + binaryBias b n)).map (·-H)

theorem binaryUnpack_eq (b n : Nat) (z : Int) :
    binaryUnpack b n z = unpack (2^b) n z := by
  unfold binaryUnpack
  dsimp only
  rw [binaryUnsigned_eq, binaryBias_eq, Int.pow_succ']
  exact unsignedDigits_bias _ (Int.pow_pos (by decide)) _ _

/-- Drop-in implementation with a power-of-two coefficient base. -/
def guardedBinaryMul (b c a : Nat) (x y : Int) : Int :=
  binaryPack (b+1) (guardFold c a (binaryUnpack b (guardCells c a) (x*y))).toList

theorem guardedBinaryMul_eq (b c a : Nat) (x y : Int) :
    guardedBinaryMul b c a x y = guardedMul (2^b) c a x y := by
  unfold guardedBinaryMul guardedMul packedProduct
  rw [binaryPack_eq, binaryUnpack_eq, Int.pow_succ']

/-- Select a coefficient half-base strictly larger than the known mass. -/
def massBits (m : Nat) : Nat := m.log2+1

theorem massBits_bound (m : Nat) : m < 2^(massBits m) := by
  by_cases h : m = 0
  · subst m; decide
  · exact (Nat.log2_lt h).mp (by unfold massBits; omega)

/-- The binary product has the same exact repacking guarantee as the
original arithmetic product, for a single mass bound. -/
theorem guardedBinaryMul_unpack (b c a : Nat) (xs ys : RankedTerms)
    (h : (mass xs * mass ys : Nat) < (2:Int)^b) :
    binaryUnpack b (guardCells c a)
      (guardedBinaryMul b c a (encodeTerms (2*2^b) xs) (encodeTerms (2*2^b) ys)) =
      (guardFold c a (coefficients (guardCells c a) (rankProduct xs ys))).toList := by
  rw [binaryUnpack_eq, guardedBinaryMul_eq]
  exact guardedMul_unpack _ _ _ _ _ h

#print axioms binaryPack_eq
#print axioms binaryUnpack_eq
#print axioms guardedBinaryMul_eq
#print axioms guardedBinaryMul_unpack
#print axioms massBits_bound

end GIR.Algebra.PackedInteger
