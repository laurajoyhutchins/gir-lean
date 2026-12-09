import GIR.Algebra.BoundedCoefficients

/-! Executable array scatter. This is a host array implementation, not yet
an operational refinement to the fixed Boolean-stack machine. -/
namespace GIR.Algebra.OwnershipQuotient

def arrayRead (xs : Array Int) (i : Nat) : Int := (xs[i]?).getD 0

def arrayTable (c a : Nat) (xs : Array Int) : Table c a := fun i => arrayRead xs i.val

def scatterStep (xs : Array Int) (target : Option Nat) (z : Int) : Array Int :=
  match target with
  | none => xs
  | some k => xs.modify k (· + z)

theorem scatterStep_size (xs : Array Int) (target : Option Nat) (z : Int) :
    (scatterStep xs target z).size = xs.size := by
  cases target <;> simp [scatterStep]

theorem scatterStep_read (xs : Array Int) (target : Option Nat) (k : Nat) (v : Int)
    (h : k < xs.size) :
    arrayRead (scatterStep xs target v) k = arrayRead xs k + (if target = some k then v else 0) := by
  cases target with
  | none => simp [scatterStep]
  | some j =>
    unfold scatterStep arrayRead
    rw [Array.getElem?_modify, Array.getElem?_eq_getElem h]
    by_cases hj : j = k <;> simp [hj]

/-- Tail-recursive descending loop. Each pair is visited once; no output
coefficient loop is nested around it. -/
def scatterRow (c a : Nat) (right : Array Int) (i : Nat) (v : Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | j+1, acc => scatterRow c a right i v j
      (scatterStep acc (cellProduct c a i j) (v * arrayRead right j))

def scatterRows (c a : Nat) (left right : Array Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | i+1, acc => scatterRows c a left right i
      (scatterRow c a right i (arrayRead left i) (cells c a) acc)

def scatter (c a : Nat) (left right : Array Int) : Array Int :=
  scatterRows c a left right (cells c a) (Array.replicate (cells c a) 0)

theorem scatterRow_size (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) :
    (scatterRow c a right i v n acc).size = acc.size := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [scatterRow, ih, scatterStep_size]

theorem scatterRows_size (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) :
    (scatterRows c a left right n acc).size = acc.size := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [scatterRows, ih, scatterRow_size]

theorem scatter_size (c a : Nat) (left right : Array Int) : (scatter c a left right).size = cells c a := by
  simp [scatter, scatterRows_size]

private theorem row_read (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) (k : Nat)
    (h : k < acc.size) :
    arrayRead (scatterRow c a right i v n acc) k = arrayRead acc k + v *
      cellSum n (fun j => arrayRead right j * (if cellProduct c a i j = some k then 1 else 0)) := by
  induction n generalizing acc with
  | zero => simp [scatterRow, cellSum]
  | succ n ih =>
    simp only [scatterRow, cellSum]
    rw [ih _ (by rwa [scatterStep_size]), scatterStep_read _ _ _ _ h, Int.mul_add]
    by_cases he : cellProduct c a i n = some k <;> simp [he] <;> omega

private theorem rows_read (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) (k : Nat)
    (h : k < acc.size) :
    arrayRead (scatterRows c a left right n acc) k = arrayRead acc k +
      cellSum n (fun i => arrayRead left i * cellSum (cells c a)
        (fun j => arrayRead right j * (if cellProduct c a i j = some k then 1 else 0))) := by
  induction n generalizing acc with
  | zero => simp [scatterRows, cellSum]
  | succ n ih =>
    simp only [scatterRows, cellSum]
    rw [ih _ (by rwa [scatterRow_size]), row_read _ _ _ _ _ _ _ _ h]
    omega

private theorem read_arrayTable (c a : Nat) (xs : Array Int) (i : Nat) (h : i < cells c a) :
    read c a (arrayTable c a xs) i = arrayRead xs i := by simp [read, h, arrayTable]

private theorem sum_congr (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) : cellSum n f = cellSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cellSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- The actual mutable-array-style scatter agrees with the independently
proved gather specification, with no key or nonzero-coefficient invariant. -/
theorem scatter_correct (c a : Nat) (left right : Array Int) :
    arrayTable c a (scatter c a left right) = convolve c a (arrayTable c a left) (arrayTable c a right) := by
  funext k
  change arrayRead (scatter c a left right) k.val = convolve c a (arrayTable c a left) (arrayTable c a right) k
  unfold scatter convolve
  have hk : k.val < (Array.replicate (cells c a) (0 : Int)).size := by simp
  rw [rows_read c a left right (cells c a) _ k.val hk]
  have hz : arrayRead (Array.replicate (cells c a) (0 : Int)) k.val = 0 := by
    unfold arrayRead
    rw [Array.getElem?_eq_getElem (by simp), Array.getElem_replicate]
    rfl
  rw [hz, Int.zero_add]
  apply sum_congr
  intro i hi
  rw [read_arrayTable _ _ _ _ hi]
  apply congrArg (fun z => arrayRead left i * z)
  apply sum_congr
  intro j hj
  rw [read_arrayTable _ _ _ _ hj]

/-- Instrument the same pair updates with a structural visit count. -/
def countedRow (c a : Nat) (right : Array Int) (i : Nat) (v : Int) : Nat → Array Int × Nat → Array Int × Nat
  | 0, acc => acc
  | j+1, (acc,t) => countedRow c a right i v j
      (scatterStep acc (cellProduct c a i j) (v * arrayRead right j), t+1)

def countedRows (c a : Nat) (left right : Array Int) : Nat → Array Int × Nat → Array Int × Nat
  | 0, acc => acc
  | i+1, acc => countedRows c a left right i
      (countedRow c a right i (arrayRead left i) (cells c a) acc)

theorem countedRow_eq (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) (t : Nat) :
    countedRow c a right i v n (acc,t) = (scatterRow c a right i v n acc, t+n) := by
  induction n generalizing acc t with
  | zero => simp [countedRow, scatterRow]
  | succ n ih => simp [countedRow, scatterRow, ih]; omega

theorem countedRows_eq (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) (t : Nat) :
    countedRows c a left right n (acc,t) = (scatterRows c a left right n acc, t+n*cells c a) := by
  induction n generalizing acc t with
  | zero => simp [countedRows, scatterRows]
  | succ n ih => simp [countedRows, scatterRows, countedRow_eq, ih, Nat.succ_mul]; omega

def countedScatter (c a : Nat) (left right : Array Int) : Array Int × Nat :=
  countedRows c a left right (cells c a) (Array.replicate (cells c a) 0,0)

/-- Exactly D² visits, including discarded pairs. This is not a bit cost. -/
theorem countedScatter_eq (c a : Nat) (left right : Array Int) :
    countedScatter c a left right = (scatter c a left right, cells c a * cells c a) := by
  simp [countedScatter, scatter, countedRows_eq]

/-- Directly accumulate projected sparse terms in a fixed array. -/
def scatterTerm (c a : Nat) (acc : Array Int) (t : Exponent × Int) : Array Int :=
  scatterStep acc ((project c a t.1).map (index c a)) t.2

def pack (c a : Nat) (p : Poly) : Array Int :=
  p.foldl (scatterTerm c a) (Array.replicate (cells c a) 0)

private theorem packFold_size (c a : Nat) (p : Poly) (acc : Array Int) :
    (p.foldl (scatterTerm c a) acc).size = acc.size := by
  induction p generalizing acc with
  | nil => rfl
  | cons t p ih => simp [ih, scatterTerm, scatterStep_size]

theorem pack_size (c a : Nat) (p : Poly) : (pack c a p).size = cells c a := by
  simp [pack, packFold_size]

private theorem packFold_read (c a : Nat) (p : Poly) (acc : Array Int) (k : Nat) (h : k < acc.size) :
    arrayRead (p.foldl (scatterTerm c a) acc) k = arrayRead acc k +
      observe (pull c a (fun j => if j = k then 1 else 0)) p := by
  induction p generalizing acc with
  | nil => simp [observe]
  | cons t p ih =>
    rcases t with ⟨e,z⟩
    simp only [List.foldl_cons]
    rw [ih _ (by simpa [scatterTerm, scatterStep_size] using h)]
    unfold scatterTerm
    rw [scatterStep_read _ _ _ _ h]
    change _ = arrayRead acc k + (z * pull c a (fun j => if j = k then 1 else 0) e +
      observe (pull c a (fun j => if j = k then 1 else 0)) p)
    cases hp : project c a e with
    | none => simp [hp, pull]
    | some r => by_cases hr : index c a r = k <;> simp [hp, pull, hr] <;> omega

theorem pack_correct (c a : Nat) (p : Poly) : arrayTable c a (pack c a p) = dense c a p := by
  funext k
  change arrayRead (pack c a p) k.val = dense c a p k
  have hk : k.val < (Array.replicate (cells c a) (0 : Int)).size := by simp
  unfold pack
  rw [packFold_read _ _ _ _ _ hk]
  have hz : arrayRead (Array.replicate (cells c a) (0 : Int)) k.val = 0 := by
    unfold arrayRead
    rw [Array.getElem?_eq_getElem hk, Array.getElem_replicate]
    rfl
  rw [hz, Int.zero_add]
  rfl

theorem scatter_pack_correct (c a : Nat) (p q : Poly) :
    arrayTable c a (scatter c a (pack c a p) (pack c a q)) = dense c a (mul p q) := by
  rw [scatter_correct, pack_correct, pack_correct, dense_mul]

/-- Successful targets are physically in range; no admitted update is lost. -/
theorem cellProduct_lt (c a i j k : Nat) (h : cellProduct c a i j = some k) : k < cells c a := by
  unfold cellProduct combine at h
  cases hp : project c a (List.zipWith (·+·) (decode c a i) (decode c a j)) with
  | none => simp [hp] at h
  | some p =>
    simp [hp] at h
    rw [← h]
    exact project_index_lt _ _ _ _ hp

/-- Preserve the original product seed and factor order. -/
def scatterProduct (c a u : Nat) (ps : List Poly) : Array Int :=
  ps.foldl (fun acc p => scatter c a acc (pack c a p)) (pack c a (scalar u 1))

private theorem scatterFold_correct (c a : Nat) (ps : List Poly) (p : Poly) (acc : Array Int)
    (h : arrayTable c a acc = dense c a p) :
    arrayTable c a (ps.foldl (fun x q => scatter c a x (pack c a q)) acc) = dense c a (ps.foldl mul p) := by
  induction ps generalizing acc p with
  | nil => exact h
  | cons q qs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [scatter_correct, h, pack_correct, dense_mul]

theorem scatterProduct_correct (c a u : Nat) (ps : List Poly) :
    arrayTable c a (scatterProduct c a u ps) = dense c a (product u ps) :=
  scatterFold_correct c a ps _ _ (pack_correct c a _)

theorem scatterProduct_owned (c a u : Nat) (ps : List Poly) :
    ownedTable c a (arrayTable c a (scatterProduct c a u ps)) = ownedSum c a (product u ps) := by
  rw [scatterProduct_correct, dense_owned]

example : scatter 1 0 #[2,3] #[4,-2] = #[8,8] := by decide
example : scatter 1 0 #[0,3] #[0,-2] = #[0,0] := by decide
example : scatter 0 0 #[7] #[-3] = #[-21] := by decide
example : pack 2 1 [([3,2,0],7),([9,2,100],-7),([3,3],19)] = Array.replicate 12 0 := by decide
example : (countedScatter 2 1 #[] #[]).2 = 144 := by decide

#print axioms scatter_size
#print axioms scatter_correct
#print axioms countedScatter_eq
#print axioms pack_size
#print axioms pack_correct
#print axioms scatter_pack_correct
#print axioms cellProduct_lt
#print axioms scatterProduct_correct
#print axioms scatterProduct_owned
end GIR.Algebra.OwnershipQuotient
