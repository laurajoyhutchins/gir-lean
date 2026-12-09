import GIR.Algebra.OwnershipQuotient

namespace GIR.Algebra.OwnershipQuotient

/-- Multiply projected basis exponents using the canonical projection. -/
def combine (c a : Nat) (x y : List Nat) : Option (List Nat) :=
  ownerKey c a (List.zipWith (·+·) x y)

theorem project_add (c a : Nat) (x y : List Nat) :
    ownerKey c a (List.zipWith (·+·) x y) =
      (ownerKey c a x).bind (fun p => (ownerKey c a y).bind (combine c a p)) := by
  rw [ownerKey_mul]
  cases hx : ownerKey c a x <;> cases hy : ownerKey c a y <;>
    simp [keyMul, combine, hx, hy]

/-- Number of cells; the current digit is least significant. -/
def cells (c : Nat) : Nat → Nat
  | 0 => c+1
  | a+1 => (c+2) * cells c a

def index (c : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | a+1, x :: xs => x * cells c a + index c a xs

theorem cells_formula (c a : Nat) : cells c a = (c+1)*(c+2)^a := by
  induction a with
  | zero => simp [cells]
  | succ a ih => simp [cells, ih, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem cells_pos (c a : Nat) : 0 < cells c a := by
  induction a with
  | zero => simp [cells]
  | succ a ih => exact Nat.mul_pos (by omega) ih

theorem project_index_lt (c a : Nat) (e p : List Nat)
    (h : ownerKey c a e = some p) : index c a p < cells c a := by
  induction a generalizing e p with
  | zero =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons x xs =>
      by_cases hx : x ≤ c
      · simp [ownerKey, hx] at h
        subst p
        simp [index, cells]; omega
      · simp [ownerKey, hx] at h
  | succ a ih =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons x xs =>
      cases hp : ownerKey c a xs with
      | none => simp [ownerKey, hp] at h
      | some q =>
        simp [ownerKey, hp] at h
        subst p
        have hq := ih xs q hp
        have hm : min (c+1) x + 1 ≤ c+2 := by omega
        have hmul := Nat.mul_le_mul_right (cells c a) hm
        rw [Nat.add_mul, Nat.one_mul] at hmul
        simp only [index, cells]
        omega

/-- Mixed-radix decoding, with the current coordinate as the least significant digit. -/
def decode (c : Nat) : Nat → Nat → List Nat
  | 0, i => [i]
  | a+1, i => i / cells c a :: decode c a (i % cells c a)

theorem decode_valid (c a i : Nat) (h : i < cells c a) :
    ownerKey c a (decode c a i) = some (decode c a i) := by
  induction a generalizing i with
  | zero =>
    simp [cells] at h
    simp [decode, ownerKey, show i ≤ c by omega]
  | succ a ih =>
    have hm := Nat.mod_lt i (cells_pos c a)
    have hd : i / cells c a < c+2 := (Nat.div_lt_iff_lt_mul (cells_pos c a)).2 h
    simp [decode, ownerKey, ih _ hm, Nat.min_eq_right (show i / cells c a ≤ c+1 by omega)]

theorem index_decode (c a i : Nat) (h : i < cells c a) :
    index c a (decode c a i) = i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    simp only [decode, index, ih _ (Nat.mod_lt i (cells_pos c a))]
    rw [Nat.mul_comm, Nat.div_add_mod]

theorem decode_index (c a : Nat) (p : List Nat) (h : ownerKey c a p = some p) :
    decode c a (index c a p) = p := by
  induction a generalizing p with
  | zero =>
    cases p with
    | nil => simp [ownerKey] at h
    | cons x xs =>
      by_cases hx : x ≤ c
      · simp [ownerKey, hx] at h
        simp [decode, index, ← h]
      · simp [ownerKey, hx] at h
  | succ a ih =>
    cases p with
    | nil => simp [ownerKey] at h
    | cons x xs =>
      cases hp : ownerKey c a xs with
      | none => simp [ownerKey, hp] at h
      | some q =>
        simp [ownerKey, hp] at h
        obtain ⟨_, hxs⟩ := h
        subst q
        have hx := project_index_lt c a xs xs hp
        simp only [decode, index]
        rw [Nat.mul_comm x, Nat.mul_add_div (cells_pos c a), Nat.div_eq_of_lt hx,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, ih xs hp]

/-- Injectivity is a consequence of the inverse, not a separate induction. -/
theorem index_injective (c a : Nat) (p q : List Nat)
    (hp : ownerKey c a p = some p) (hq : ownerKey c a q = some q)
    (he : index c a p = index c a q) : p = q := by
  rw [← decode_index c a p hp, ← decode_index c a q hq, he]

/-- A cap bounded by a linear function of the terminal size gives the
rectangular allocation bound used by the uniform envelope. -/
theorem cells_le_rectangular (c a u n : Nat) (hc : c ≤ 3*n) (ha : a < u) :
    cells c a ≤ (3*n+2)^u := by
  rw [cells_formula]
  calc
    _ ≤ (3*n+2)*(3*n+2)^a :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) a)
    _ = (3*n+2)^(a+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (3*n+2)^u := Nat.pow_le_pow_right (by omega) (by omega)

theorem scheduled_large_cap_le (a b n : Nat) (h : a ≤ b) : 3*a*n/b ≤ 3*n := by
  apply Nat.div_le_of_le_mul
  calc
    3*a*n = a*(3*n) := by ac_rfl
    _ ≤ b*(3*n) := Nat.mul_le_mul_right _ h

example : ownerKey 2 1 [9,2,100] = some [3,2] := by decide
example : ownerKey 2 1 [9,3,100] = none := by decide
example : combine 2 1 [3,1] [2,1] = some [3,2] := by decide
example : combine 2 1 [3,2] [0,1] = none := by decide
example : index 2 1 [3,2] = 11 := by decide

#print axioms cells_le_rectangular
#print axioms scheduled_large_cap_le
#print axioms decode_valid
#print axioms index_decode
#print axioms decode_index
#print axioms index_injective

#print axioms cells_formula
#print axioms project_index_lt

#print axioms project_add

end GIR.Algebra.OwnershipQuotient
