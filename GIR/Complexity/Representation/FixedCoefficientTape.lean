import GIR.Algebra.DenseResources

/-! Flat sign-magnitude coefficient cells. Width and index are runtime data;
there are no exponent keys, separators, or variable-length records. -/
namespace GIR.Complexity.FixedCoefficientTape

/-- Little-endian fixed width magnitude. The caller proves that it fits. -/
def magnitudeBits : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, n => (n % 2 == 1) :: magnitudeBits w (n/2)

def magnitudeValue : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*magnitudeValue bs

theorem magnitudeBits_length (w n : Nat) : (magnitudeBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [magnitudeBits, ih]

theorem magnitudeBits_value (w n : Nat) (h : n < 2^w) :
    magnitudeValue (magnitudeBits w n) = n := by
  induction w generalizing n with
  | zero => have hn : n = 0 := by simp at h; omega
            simp [hn, magnitudeBits, magnitudeValue]
  | succ w ih =>
    have hd : n/2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using h)
    simp only [magnitudeBits, magnitudeValue, ih _ hd]
    have hm := Nat.mod_add_div n 2
    rcases Nat.mod_two_eq_zero_or_one n with he | he <;> simp [he, Bool.toNat] at hm ⊢ <;> omega

def encodeCell (w : Nat) (z : Int) : List Bool :=
  decide (z < 0) :: magnitudeBits w z.natAbs

def decodeCell : List Bool → Int
  | [] => 0
  | s::bs => if s then -(magnitudeValue bs : Int) else (magnitudeValue bs : Int)

@[simp] theorem encodeCell_length (w : Nat) (z : Int) : (encodeCell w z).length = w+1 := by
  simp [encodeCell, magnitudeBits_length]

theorem decodeCell_encode (w : Nat) (z : Int) (h : z.natAbs < 2^w) :
    decodeCell (encodeCell w z) = z := by
  simp only [encodeCell, decodeCell, magnitudeBits_value _ _ h, decide_eq_true_eq]
  split
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; omega
  · exact Int.ofNat_natAbs_of_nonneg (by omega)

def encodeTable (w : Nat) (xs : List Int) : List Bool := xs.flatMap (encodeCell w)

@[simp] theorem encodeTable_length (w : Nat) (xs : List Int) :
    (encodeTable w xs).length = xs.length*(w+1) := by
  induction xs with
  | nil => simp [encodeTable]
  | cons x xs ih =>
    change (encodeCell w x ++ encodeTable w xs).length = (xs.length+1)*(w+1)
    rw [List.length_append, encodeCell_length, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Read the raw fixed-width cell at the supplied numeric index. -/
def cellBits (w i : Nat) (tape : List Bool) : List Bool :=
  (tape.drop (i*(w+1))).take (w+1)

/-- Specification of replacement, not a constant-time tape operation. -/
def replaceBits (w i : Nat) (tape word : List Bool) : List Bool :=
  tape.take (i*(w+1)) ++ word ++ tape.drop (i*(w+1)+(w+1))

private theorem table_split (w : Nat) (pre post : List Int) (z : Int) :
    encodeTable w (pre ++ z::post) = encodeTable w pre ++ encodeCell w z ++ encodeTable w post := by
  simp [encodeTable, List.flatMap_append, List.append_assoc]

theorem cellBits_at (w : Nat) (pre post : List Int) (z : Int) :
    cellBits w pre.length (encodeTable w (pre ++ z::post)) = encodeCell w z := by
  unfold cellBits
  rw [table_split, ← encodeTable_length w pre]
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_refl _)]
  simp only [List.drop_length, List.nil_append]
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

theorem replaceBits_at (w : Nat) (pre post : List Int) (z v : Int) :
    replaceBits w pre.length (encodeTable w (pre ++ z::post)) (encodeCell w v) =
      encodeTable w (pre ++ v::post) := by
  unfold replaceBits
  rw [table_split, table_split, ← encodeTable_length w pre]
  have ht : (encodeTable w pre ++ encodeCell w z ++ encodeTable w post).take (encodeTable w pre).length = encodeTable w pre := by
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [ht, ← List.drop_drop, List.append_assoc (encodeTable w pre) (encodeCell w z)]
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  rw [← encodeCell_length w z, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

/-- An admitted cell read returns the represented signed integer. -/
theorem read_correct (w : Nat) (pre post : List Int) (z : Int) (hz : z.natAbs < 2^w) :
    decodeCell (cellBits w pre.length (encodeTable w (pre ++ z::post))) = z := by
  rw [cellBits_at, decodeCell_encode _ _ hz]

/-- A replacement preserves every other cell, including zero cells. -/
theorem replace_correct (w : Nat) (pre post : List Int) (z v : Int) :
    replaceBits w pre.length (encodeTable w (pre ++ z::post)) (encodeCell w v) =
      encodeTable w ((pre ++ z::post).set pre.length v) := by
  rw [replaceBits_at, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Decompose any admitted numeric cell index into its unique prefix and tail. -/
theorem read_index (w i : Nat) (xs : List Int) (hi : i < xs.length)
    (hz : xs[i].natAbs < 2^w) :
    decodeCell (cellBits w i (encodeTable w xs)) = xs[i] := by
  let pre := xs.take i
  let post := xs.drop (i+1)
  have hp : pre.length = i := by simp [pre, Nat.min_eq_left (by omega : i ≤ xs.length)]
  have hs : pre ++ xs[i]::post = xs := by
    rw [show xs[i]::post = xs.drop i from List.getElem_cons_drop hi]
    exact List.take_append_drop _ _
  have h := read_correct w pre post xs[i] hz
  rw [hp, hs] at h
  exact h

theorem replace_index (w i : Nat) (xs : List Int) (v : Int) (hi : i < xs.length) :
    replaceBits w i (encodeTable w xs) (encodeCell w v) = encodeTable w (xs.set i v) := by
  let pre := xs.take i
  let post := xs.drop (i+1)
  have hp : pre.length = i := by simp [pre, Nat.min_eq_left (by omega : i ≤ xs.length)]
  have hs : pre ++ xs[i]::post = xs := by
    rw [show xs[i]::post = xs.drop i from List.getElem_cons_drop hi]
    exact List.take_append_drop _ _
  have h := replace_correct w pre post xs[i] v
  rw [hp, hs] at h
  exact h

open GIR.Algebra.OwnershipQuotient

/-- Direct read from the encoded array used by dense scatter. -/
theorem array_read (w i : Nat) (xs : Array Int) (hi : i < xs.size)
    (h : arrayMass xs < 2^w) :
    decodeCell (cellBits w i (encodeTable w xs.toList)) = arrayRead xs i := by
  have hh : i < xs.toList.length := by simpa using hi
  have he : xs.toList[i] = arrayRead xs i := by
    rw [Array.getElem_toList]
    simp [arrayRead, Array.getElem?_eq_getElem hi]
  rw [← he]
  apply read_index w i xs.toList hh
  rw [he]
  exact coefficient_fits xs i w hi h

/-- The exact encoded effect of one successful scatter update. The caller
must reserve room for the new signed value using the intermediate mass bound. -/
theorem scatter_write (w i : Nat) (xs : Array Int) (z : Int) (hi : i < xs.size) :
    replaceBits w i (encodeTable w xs.toList) (encodeCell w (arrayRead xs i + z)) =
      encodeTable w (scatterStep xs (some i) z).toList := by
  rw [replace_index w i xs.toList _ (by simpa using hi)]
  simp only [scatterStep, Array.toList_modify, List.modify_eq_set]
  have he : xs.toList[i]? = xs[i]? := by
    rw [List.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi, Array.getElem_toList]
  rw [he]
  rfl

/-- Offset and cell lie within the exact tape allocation. -/
theorem cell_in_range (w D i : Nat) (hi : i < D) :
    i*(w+1)+(w+1) ≤ D*(w+1) := by
  calc
    _ = (i+1)*(w+1) := by simp [Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

example : encodeTable 3 [0,-3,5] = [false,false,false,false,true,true,true,false,false,true,false,true] := by decide
example : decodeCell (cellBits 3 1 (encodeTable 3 [0,-3,5])) = -3 := by decide
example : replaceBits 3 1 (encodeTable 3 [0,-3,5]) (encodeCell 3 0) = encodeTable 3 [0,0,5] := by decide

#print axioms magnitudeBits_value
#print axioms decodeCell_encode
#print axioms encodeTable_length
#print axioms read_correct
#print axioms replace_correct
#print axioms read_index
#print axioms replace_index
#print axioms array_read
#print axioms scatter_write
#print axioms cell_in_range
end GIR.Complexity.FixedCoefficientTape
