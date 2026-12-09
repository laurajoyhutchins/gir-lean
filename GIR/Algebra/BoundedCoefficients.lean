import GIR.Algebra.OwnershipQuotient
import GIR.Algebra.CoefficientAlgebra

/-! Exact coefficient semantics of the bounded ownership quotient. -/
namespace GIR.Algebra.OwnershipQuotient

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

theorem index_decode (c a i : Nat) (h : i < cells c a) :
    index c a (decode c a i) = i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    simp only [decode, index, ih _ (Nat.mod_lt i (cells_pos c a))]
    rw [Nat.mul_comm, Nat.div_add_mod]

theorem decode_index (c a : Nat) (p : List Nat) (h : project c a p = some p) :
    decode c a (index c a p) = p := by
  have hi := project_index_lt c a p p h
  apply index_injective c a _ _ (decode_valid c a _ hi) h
  exact index_decode c a _ hi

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

/-- Reuse the canonical owner search, rather than introduce a new owner rule. -/
theorem owner_findIdx (c : Nat) (e : Exponent) :
    owner c e = e.findIdx? (fun d => d ≤ c) := by
  simpa [owner] using (List.findIdx?_eq_fst_find?_zipIdx (xs := e) (p := fun d => decide (d ≤ c))).symm

def ownedKey (c : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | 0, x :: _ => x ≤ c
  | a+1, x :: xs => (x == c+1) && ownedKey c a xs

theorem project_owned (c a : Nat) (e : Exponent) :
    ((project c a e).any (ownedKey c a)) = (owner c e == some a) := by
  rw [owner_findIdx]
  induction a generalizing e with
  | zero =>
    cases e with
    | nil => rfl
    | cons x xs =>
      by_cases hx : x ≤ c <;> simp [project, ownedKey, List.findIdx?_cons, hx]
  | succ a ih =>
    cases e with
    | nil => rfl
    | cons x xs =>
      simp only [project, List.findIdx?_cons]
      by_cases hx : x ≤ c
      · cases project c a xs <;> simp [ownedKey, hx, Nat.min_eq_right (show x ≤ c+1 by omega), show x ≠ c+1 by omega]
      · have hs : min (c+1) x = c+1 := Nat.min_eq_left (by omega)
        have hi := ih xs
        cases hf : xs.findIdx? (fun d => d ≤ c) <;>
          cases hp : project c a xs <;> simp [hp, hf, ownedKey, hx, hs] at hi ⊢ <;> exact hi

/-- Indexed multiplication of two quotient basis cells. -/
def cellProduct (c a i j : Nat) : Option Nat :=
  (combine c a (decode c a i) (decode c a j)).map (index c a)

theorem pull_mul (c a : Nat) (w : Nat → Int) (e f : Exponent) :
    pull c a w (List.zipWith (·+·) e f) =
      pull c a (fun i => pull c a (fun j => (cellProduct c a i j).elim 0 w) f) e := by
  unfold pull
  rw [project_add]
  cases he : project c a e <;> cases hf : project c a f <;> simp
  rename_i p q
  unfold cellProduct
  rw [show decode c a (index c a p) = p from decode_index c a p (project_idem c a e p he),
      show decode c a (index c a q) = q from decode_index c a q (project_idem c a f q hf)]
  cases combine c a p q <;> rfl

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
    induction q with
    | nil => rfl
    | cons t q ih =>
      rcases t with ⟨f,v⟩
      change v * pull c a w (List.zipWith (·+·) e f) + observe (fun f => pull c a w (List.zipWith (·+·) e f)) q = 0
      rw [hz, Int.mul_zero, Int.zero_add, ih]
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

private theorem observe_zero (p : Poly) : observe (fun _ => 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,z⟩
    change z*0 + observe (fun _ => 0) p = 0
    rw [Int.mul_zero, Int.zero_add, ih]

/-- A common finite iteration specification. -/
def cellSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => cellSum n f + f n

private theorem cellSum_congr (n : Nat) (f g : Nat → Int)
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

/-- Observation of the first-owner block without the original exponent keys. -/
def ownedTable (c a : Nat) (t : Table c a) : Int :=
  cellSum (cells c a) (fun i => (if ownedKey c a (decode c a i) then 1 else 0) * read c a t i)

theorem dense_owned (c a : Nat) (p : Poly) : ownedTable c a (dense c a p) = ownedSum c a p := by
  unfold ownedTable
  rw [← dense_observe, ownedSum_observe]
  apply observe_congr
  intro e
  have h := project_owned c a e
  cases hp : project c a e with
  | none => simp [hp] at h; simp [pull, hp, h]
  | some r =>
    simp only [hp, Option.any_some] at h
    simp [pull, hp, decode_index c a r (project_idem c a e r hp), h]

/-- Product folding reuses the single binary refinement. The seed is the
projection of the original scalar, even for a malformed zero-width input. -/
theorem dense_fold_mul (c a : Nat) (ps : List Poly) (p : Poly) :
    dense c a (ps.foldl mul p) =
      (ps.map (dense c a)).foldl (convolve c a) (dense c a p) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, List.map_cons, ih, dense_mul]

theorem owned_product (c a u : Nat) (ps : List Poly) :
    ownedTable c a ((ps.map (dense c a)).foldl (convolve c a) (dense c a (scalar u 1))) =
      ownedSum c a (product u ps) := by
  rw [← dense_fold_mul, dense_owned, product]

example : dense 2 1 [([7,2,0],3),([4,2,100],-3)] ⟨11,by decide⟩ = 0 := by decide
example : ownedTable 2 1 (dense 2 1 [([3,2,8],-5),([1,1,0],9),([9,3,0],8)]) = -5 := by decide
example : ownedTable 2 1 (convolve 2 1 (dense 2 1 [([2,1],3)]) (dense 2 1 [([1,1],-2)])) = -6 := by decide
example : ownedTable 2 1 (convolve 2 1 (dense 2 1 [([3,2],3)]) (dense 2 1 [([0,1],-2)])) = 0 := by decide
example : ownedTable 0 0 (dense 0 0 [([0,17],4),([1,0],9),([],8)]) = 4 := by decide

#print axioms decode_valid
#print axioms index_decode
#print axioms decode_index
#print axioms dense_add
#print axioms dense_neg
#print axioms dense_scalar
#print axioms owner_findIdx
#print axioms project_owned
#print axioms pull_mul
#print axioms projected_mul_observe
#print axioms dense_observe
#print axioms dense_mul
#print axioms dense_owned
#print axioms dense_fold_mul
#print axioms owned_product

end GIR.Algebra.OwnershipQuotient
