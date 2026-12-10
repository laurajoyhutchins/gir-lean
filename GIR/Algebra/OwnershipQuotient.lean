import Lean

namespace GIR.Algebra.OwnershipQuotient

/-- Earlier coordinates saturate, the current coordinate truncates, and the
remaining suffix is forgotten. A missing or overweight current digit is zero. -/
def project (c : Nat) : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | 0, x :: _ => if x ≤ c then some [x] else none
  | a+1, x :: xs => (project c a xs).map (fun ys => min (c+1) x :: ys)

def combine (c a : Nat) (x y : List Nat) : Option (List Nat) :=
  project c a (List.zipWith (·+·) x y)

theorem saturate_add (t x y : Nat) :
    min t (min t x + min t y) = min t (x+y) := by
  omega

theorem project_add (c a : Nat) (x y : List Nat) :
    project c a (List.zipWith (·+·) x y) =
      (project c a x).bind (fun p => (project c a y).bind (combine c a p)) := by
  induction a generalizing x y with
  | zero =>
    cases x with
    | nil => rfl
    | cons x xs =>
      cases y with
      | nil => by_cases h : x ≤ c <;> simp [project, h]
      | cons y ys =>
        by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;> by_cases hxy : x+y ≤ c <;>
          simp [project, combine, hx, hy, hxy] <;> omega
  | succ a ih =>
    cases x with
    | nil => rfl
    | cons x xs =>
      cases y with
      | nil => simp [project]
      | cons y ys =>
        simp only [List.zipWith_cons_cons, project]
        rw [ih]
        cases hx : project c a xs <;> cases hy : project c a ys <;>
          simp [combine, project, saturate_add]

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
    (h : project c a e = some p) : index c a p < cells c a := by
  induction a generalizing e p with
  | zero =>
    cases e with
    | nil => simp [project] at h
    | cons x xs =>
      by_cases hx : x ≤ c
      · simp [project, hx] at h
        subst p
        simp [index, cells]; omega
      · simp [project, hx] at h
  | succ a ih =>
    cases e with
    | nil => simp [project] at h
    | cons x xs =>
      cases hp : project c a xs with
      | none => simp [project, hp] at h
      | some q =>
        simp [project, hp] at h
        subst p
        have hq := ih xs q hp
        have hm : min (c+1) x + 1 ≤ c+2 := by omega
        have hmul := Nat.mul_le_mul_right (cells c a) hm
        rw [Nat.add_mul, Nat.one_mul] at hmul
        simp only [index, cells]
        omega

/-- Reprojection is idempotent on successful keys. -/
theorem project_idem (c a : Nat) (e p : List Nat) (h : project c a e = some p) :
    project c a p = some p := by
  induction a generalizing e p with
  | zero =>
    cases e with
    | nil => simp [project] at h
    | cons x xs =>
      by_cases hx : x ≤ c
      · simp [project, hx] at h
        subst p
        simp [project, hx]
      · simp [project, hx] at h
  | succ a ih =>
    cases e with
    | nil => simp [project] at h
    | cons x xs =>
      cases hp : project c a xs with
      | none => simp [project, hp] at h
      | some q =>
        simp [project, hp] at h
        subst p
        simp [project, ih xs q hp]

/-- Mixed-radix decoding, with the current coordinate as the least significant digit. -/
def decode (c : Nat) : Nat → Nat → List Nat
  | 0, i => [i]
  | a+1, i => i / cells c a :: decode c a (i % cells c a)

theorem decode_valid (c a i : Nat) (h : i < cells c a) :
    project c a (decode c a i) = some (decode c a i) := by
  induction a generalizing i with
  | zero =>
    simp [cells] at h
    simp [decode, project, show i ≤ c by omega]
  | succ a ih =>
    have hm := Nat.mod_lt i (cells_pos c a)
    have hd : i / cells c a < c+2 := (Nat.div_lt_iff_lt_mul (cells_pos c a)).2 h
    simp [decode, project, ih _ hm, Nat.min_eq_right (show i / cells c a ≤ c+1 by omega)]

/-- Every legal index decodes to one digit per retained coordinate. -/
theorem decode_shape (c a i : Nat) (hi : i < cells c a) :
    (decode c a i).length = a+1 ∧ ∀ n ∈ decode c a i, n ≤ c+1 := by
  induction a generalizing i with
  | zero =>
    simp only [cells] at hi
    simp only [decode, List.length_cons, List.length_nil, Nat.zero_add,
      List.mem_singleton, forall_eq, true_and]
    omega
  | succ a ih =>
    have ht := ih (i % cells c a) (Nat.mod_lt i (cells_pos c a))
    have hd : i / cells c a < c+2 :=
      (Nat.div_lt_iff_lt_mul (cells_pos c a)).2 hi
    constructor
    · simp only [decode, List.length_cons, ht.1]
    · intro n hn
      simp only [decode, List.mem_cons] at hn
      rcases hn with rfl | hn
      · omega
      · exact ht.2 n hn

theorem index_decode (c a i : Nat) (h : i < cells c a) :
    index c a (decode c a i) = i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    simp only [decode, index, ih _ (Nat.mod_lt i (cells_pos c a))]
    rw [Nat.mul_comm, Nat.div_add_mod]

theorem decode_index (c a : Nat) (p : List Nat) (h : project c a p = some p) :
    decode c a (index c a p) = p := by
  induction a generalizing p with
  | zero =>
    cases p with
    | nil => simp [project] at h
    | cons x xs =>
      by_cases hx : x ≤ c
      · simp [project, hx] at h
        simp [decode, index, ← h]
      · simp [project, hx] at h
  | succ a ih =>
    cases p with
    | nil => simp [project] at h
    | cons x xs =>
      cases hp : project c a xs with
      | none => simp [project, hp] at h
      | some q =>
        simp [project, hp] at h
        obtain ⟨_, hxs⟩ := h
        subst q
        have hx := project_index_lt c a xs xs hp
        simp only [decode, index]
        rw [Nat.mul_comm x, Nat.mul_add_div (cells_pos c a), Nat.div_eq_of_lt hx,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, ih xs hp]

/-- Injectivity is a consequence of the inverse, not a separate induction. -/
theorem index_injective (c a : Nat) (p q : List Nat)
    (hp : project c a p = some p) (hq : project c a q = some q)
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

example : project 2 1 [9,2,100] = some [3,2] := by decide
example : project 2 1 [9,3,100] = none := by decide
example : combine 2 1 [3,1] [2,1] = some [3,2] := by decide
example : combine 2 1 [3,2] [0,1] = none := by decide
example : index 2 1 [3,2] = 11 := by decide

#print axioms cells_le_rectangular
#print axioms scheduled_large_cap_le
#print axioms decode_valid
#print axioms decode_shape
#print axioms index_decode
#print axioms decode_index
#print axioms index_injective

#print axioms cells_formula
#print axioms project_index_lt
#print axioms project_idem

#print axioms saturate_add
#print axioms project_add

end GIR.Algebra.OwnershipQuotient
