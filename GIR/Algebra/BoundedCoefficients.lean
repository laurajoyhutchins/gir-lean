import GIR.Algebra.OwnershipQuotient
import GIR.Algebra.CoefficientAlgebra

/-! Exact coefficient semantics of the bounded ownership quotient. -/
namespace GIR.Algebra.OwnershipQuotient

/-- No exponent keys are stored. Entries outside the finite index range are
zero by construction; the function is a semantic table, not a machine tape. -/
abbrev Table (c a : Nat) := Fin (cells c a) → Int

/-- Pull back a bounded-table observation along the absorbing projection. -/
def pull (c a : Nat) (w : Nat → Int) (e : Exponent) : Int :=
  match project c a e with
  | none => 0
  | some p => w (index c a p)

def dense (c a : Nat) (p : Poly) : Table c a :=
  fun i => observe (pull c a (fun j => if j = i.val then 1 else 0)) p

theorem dense_add (c a : Nat) (p q : Poly) (i : Fin (cells c a)) :
    dense c a (add p q) i = dense c a p i + dense c a q i :=
  observe_add _ _ _

theorem dense_neg (c a : Nat) (p : Poly) (i : Fin (cells c a)) :
    dense c a (neg p) i = -dense c a p i := observe_neg _ _

theorem dense_scalar (c a u : Nat) (z : Int) (i : Fin (cells c a)) :
    dense c a (scalar u z) i = z * pull c a (fun j => if j = i.val then 1 else 0) (List.replicate u 0) :=
  observe_scalar _ _ _

/-- Indexed multiplication without materializing exponent lists. -/
def cellProduct (c : Nat) : Nat → Nat → Nat → Option Nat
  | 0, i, j => if i+j ≤ c then some (i+j) else none
  | a+1, i, j =>
    (cellProduct c a (i % cells c a) (j % cells c a)).map fun k =>
      min (c+1) (i / cells c a + j / cells c a) * cells c a + k

theorem cellProduct_decode (c a i j : Nat) :
    cellProduct c a i j = (combine c a (decode c a i) (decode c a j)).map (index c a) := by
  induction a generalizing i j with
  | zero => by_cases h : i+j ≤ c <;> simp [cellProduct, combine, decode, project, index, h]
  | succ a ih =>
    simp only [cellProduct, decode, combine, List.zipWith_cons_cons, project]
    rw [ih]
    unfold combine
    cases project c a (List.zipWith (·+·) (decode c a (i % cells c a)) (decode c a (j % cells c a))) <;> rfl


theorem pull_mul (c a : Nat) (w : Nat → Int) (e f : Exponent) :
    pull c a w (List.zipWith (·+·) e f) =
      pull c a (fun i => pull c a (fun j => (cellProduct c a i j).elim 0 w) f) e := by
  unfold pull
  rw [project_add]
  cases he : project c a e <;> cases hf : project c a f <;> simp
  rename_i p q
  rw [cellProduct_decode]
  rw [show decode c a (index c a p) = p from decode_index c a p (project_idem c a e p he),
      show decode c a (index c a q) = q from decode_index c a q (project_idem c a f q hf)]
  cases combine c a p q <;> rfl

private theorem observe_zero (p : Poly) : observe (fun _ => 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,z⟩
    change z*0 + observe (fun _ => 0) p = 0
    rw [Int.mul_zero, Int.zero_add, ih]

/-- Convolution identity before finite summation is regrouped into table cells. -/
theorem projected_mul_observe (c a : Nat) (w : Nat → Int) (p q : Poly) :
    observe (pull c a w) (mul p q) =
      observe (pull c a (fun i => observe (pull c a (fun j => (cellProduct c a i j).elim 0 w)) q)) p := by
  rw [observe_mul]
  apply observe_congr
  intro e
  cases he : project c a e with
  | none =>
    have hz : ∀ f, pull c a w (List.zipWith (·+·) e f) = 0 := by
      intro f
      rw [pull_mul]
      simp [pull, he]
    rw [show pull c a (fun i => observe (pull c a (fun j => (cellProduct c a i j).elim 0 w)) q) e = 0 by simp [pull, he]]
    rw [observe_congr q _ (fun _ => 0) hz, observe_zero]
  | some r =>
    change _ = pull c a (fun i => observe (pull c a (fun j => (cellProduct c a i j).elim 0 w)) q) e
    rw [show pull c a (fun i => observe (pull c a (fun j => (cellProduct c a i j).elim 0 w)) q) e =
      observe (pull c a (fun j => (cellProduct c a (index c a r) j).elim 0 w)) q by simp [pull, he]]
    apply observe_congr
    intro f
    rw [pull_mul]
    simp [pull, he]

/-- Zero-extended read, so the sum over numeric indices has no dependent
index casts. All actual visits below are strictly within the table. -/
def read (c a : Nat) (t : Table c a) (i : Nat) : Int :=
  if h : i < cells c a then t ⟨i,h⟩ else 0

/-- A common finite iteration specification. -/
def cellSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => cellSum n f + f n

theorem cellSum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i = g i) : cellSum n f = cellSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cellSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem cellSum_delta (n j : Nat) (w : Nat → Int) :
    cellSum n (fun i => if j = i then w i else 0) = if j < n then w j else 0 := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih =>
    simp only [cellSum, ih]
    by_cases h : j < n
    · simp [h, show j ≠ n by omega, show j < n+1 by omega]
    · by_cases he : j = n
      · subst j; simp
      · simp [h, he, show ¬ j < n+1 by omega]

private theorem cellSum_zero (n : Nat) : cellSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cellSum, ih]

private theorem observe_cellSum (n : Nat) (p : Poly) (w : Nat → Exponent → Int) :
    observe (fun e => cellSum n (fun i => w i e)) p = cellSum n (fun i => observe (w i) p) := by
  induction n with
  | zero => exact observe_zero p
  | succ n ih =>
    simp only [cellSum, observe_weight_add, ih]

/-- Regroup any signed polynomial observation into the bounded table. -/
theorem dense_observe (c a : Nat) (p : Poly) (w : Nat → Int) :
    observe (pull c a w) p = cellSum (cells c a) (fun i => w i * read c a (dense c a p) i) := by
  have h : ∀ e, pull c a w e = cellSum (cells c a) (fun i => w i * pull c a (fun j => if j = i then 1 else 0) e) := by
    intro e
    cases hp : project c a e with
    | none =>
      simp only [pull, hp, Int.mul_zero]
      exact (cellSum_zero _).symm
    | some r =>
      simp only [pull, hp]
      rw [cellSum_congr _ _ (fun i => if index c a r = i then w i else 0) (by
        intro i _; split <;> simp), cellSum_delta]
      simp [project_index_lt c a e r hp]
  rw [observe_congr p _ _ h, observe_cellSum]
  apply cellSum_congr
  intro i hi
  simp only [read, hi, dite_true]
  exact observe_weight_mul p _ _

/-- Only indices and coefficients enter this convolution specification. -/
def convolve (c a : Nat) (p q : Table c a) : Table c a := fun k =>
  cellSum (cells c a) (fun i => read c a p i *
    cellSum (cells c a) (fun j => read c a q j *
      (if cellProduct c a i j = some k.val then 1 else 0)))

/-- Full signed dense convolution refinement, including repeated keys,
negative coefficients, cancellations and discarded terms. -/
theorem dense_mul (c a : Nat) (p q : Poly) :
    dense c a (mul p q) = convolve c a (dense c a p) (dense c a q) := by
  funext k
  unfold dense convolve
  rw [projected_mul_observe, dense_observe]
  apply cellSum_congr
  intro i _
  rw [dense_observe]
  rw [Int.mul_comm]
  apply congrArg (fun z : Int => read c a (dense c a p) i * z)
  apply cellSum_congr
  intro j _
  cases cellProduct c a i j <;> simp [Int.mul_comm] <;> rfl

theorem cells_base_le (c a : Nat) : c+1 ≤ cells c a := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    simp only [cells]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

theorem project_owned_index (c a : Nat) (e : Exponent) :
    ((project c a e).any (fun p => decide (cells c a - (c+1) ≤ index c a p))) = (owner c e == some a) := by
  rw [owner_eq_findIdx]
  induction a generalizing e with
  | zero =>
    cases e with
    | nil => rfl
    | cons x xs =>
      by_cases hx : x ≤ c <;> simp [project, cells, List.findIdx?_cons, hx]
  | succ a ih =>
    cases e with
    | nil => rfl
    | cons x xs =>
      have hb := cells_base_le c a
      have hmul : (c+1)*cells c a + cells c a = (c+2)*cells c a := by
        rw [Nat.mul_comm (c+2), Nat.mul_succ, Nat.mul_comm (cells c a) (c+1)]
      have h := ih xs
      cases hp : project c a xs with
      | none =>
        simp [hp] at h
        by_cases hx : x ≤ c
        · simp [project, hp, List.findIdx?_cons, hx]
        · cases hf : xs.findIdx? (fun d => d ≤ c) <;> simp [hf] at h <;> simp [project, List.findIdx?_cons, *]
      | some p =>
        have hi := project_index_lt c a xs p hp
        by_cases hx : x ≤ c
        · have hmin : min (c+1) x = x := Nat.min_eq_right (by omega)
          have hle := Nat.mul_le_mul_right (cells c a) (show x+1 ≤ c+1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle
          have hlt : ¬ (c+2)*cells c a ≤ x*cells c a + index c a p + (c+1) := by omega
          simp [project, hp, List.findIdx?_cons, hx, hmin, cells, index, hlt]
        · have hmin : min (c+1) x = c+1 := Nat.min_eq_left (by omega)
          have he : ((c+2)*cells c a - (c+1) ≤ (c+1)*cells c a + index c a p) ↔
            cells c a - (c+1) ≤ index c a p := by omega
          simp only [project, hp, Option.map_some, Option.any_some, index, cells, hmin, he]
          simp [hp] at h
          cases hf : xs.findIdx? (fun d => d ≤ c) <;> simp [hf] at h <;> simp [List.findIdx?_cons, *]

private theorem cellSum_suffix (b n : Nat) (f : Nat → Int) :
    cellSum (b+n) (fun i => if b ≤ i then f i else 0) =
      cellSum n (fun i => f (b+i)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, cellSum]
    rw [cellSum_congr b _ (fun _ => 0) (by intro i hi; simp [show ¬ b ≤ i by omega]), cellSum_zero]
  | succ n ih =>
    rw [Nat.add_succ, cellSum, ih, cellSum]
    simp

/-- Read only the final contiguous block of c+1 owned coefficients. -/
def ownedTable (c a : Nat) (t : Table c a) : Int :=
  cellSum (c+1) (fun i => read c a t (cells c a - (c+1)+i))

theorem dense_owned (c a : Nat) (p : Poly) : ownedTable c a (dense c a p) = ownedSum c a p := by
  unfold ownedTable
  let b := cells c a - (c+1)
  have hb : b+(c+1) = cells c a := Nat.sub_add_cancel (cells_base_le c a)
  rw [← cellSum_suffix b (c+1), hb]
  have hweight : cellSum (cells c a) (fun i => if b ≤ i then read c a (dense c a p) i else 0) =
      cellSum (cells c a) (fun i => (if b ≤ i then 1 else 0) * read c a (dense c a p) i) := by
    apply cellSum_congr
    intro i _
    split <;> simp
  rw [hweight, ← dense_observe, ownedSum_observe]
  apply observe_congr
  intro e
  have h := project_owned_index c a e
  cases hp : project c a e with
  | none => simp [hp] at h; simp [pull, hp, h]
  | some r =>
    simp only [hp, Option.any_some] at h
    simp [pull, hp, b, ← h]

example : dense 2 1 [([7,2,0],3),([4,2,100],-3)] ⟨11,by decide⟩ = 0 := by decide
example : ownedTable 2 1 (dense 2 1 [([3,2,8],-5),([1,1,0],9),([9,3,0],8)]) = -5 := by decide
example : ownedTable 2 1 (convolve 2 1 (dense 2 1 [([2,1],3)]) (dense 2 1 [([1,1],-2)])) = -6 := by decide
example : ownedTable 2 1 (convolve 2 1 (dense 2 1 [([3,2],3)]) (dense 2 1 [([0,1],-2)])) = 0 := by decide
example : ownedTable 0 0 (dense 0 0 [([0,17],4),([1,0],9),([],8)]) = 4 := by decide

#print axioms dense_add
#print axioms dense_neg
#print axioms dense_scalar
#print axioms cellProduct_decode
#print axioms pull_mul
#print axioms projected_mul_observe
#print axioms dense_observe
#print axioms dense_mul
#print axioms project_owned_index
#print axioms dense_owned

end GIR.Algebra.OwnershipQuotient
