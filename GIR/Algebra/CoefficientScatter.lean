import GIR.Algebra.BoundedCoefficients
import GIR.Algebra.DensePairUpdate
import GIR.Foundations.ResourceFold
import GIR.Algebra.Interpretation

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

/-- One semantic convolution operation: route a pair and add its product.
The left coefficient is loaded once by the row controller. -/
def pairScatter (c a : Nat) (right : Array Int) (i : Nat) (v : Int)
    (j : Nat) (acc : Array Int) : Array Int :=
  scatterStep acc (cellProduct c a i j) (v * arrayRead right j)

/-- The compiler-facing list operation is the exact observation of
the actual convolution update, including out-of-range and dropped targets. -/
theorem pairScatter_toList (c a : Nat) (right : Array Int) (i : Nat) (v : Int)
    (j : Nat) (acc : Array Int) :
    (pairScatter c a right i v j acc).toList =
      GIR.Algebra.DensePairUpdate.applyPair (cellProduct c a i j) v
        (arrayRead right j) acc.toList := by
  unfold pairScatter
  cases h : cellProduct c a i j <;>
    simp [scatterStep,GIR.Algebra.DensePairUpdate.applyPair,Array.toList_modify,h]

#print axioms pairScatter_toList

/-- Tail-recursive descending loop. Each pair is visited once; no output
coefficient loop is nested around it. -/
def scatterRow (c a : Nat) (right : Array Int) (i : Nat) (v : Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | j+1, acc => scatterRow c a right i v j
      (pairScatter c a right i v j acc)

def scatterRows (c a : Nat) (left right : Array Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | i+1, acc => scatterRows c a left right i
      (scatterRow c a right i (arrayRead left i) (cells c a) acc)

def scatter (c a : Nat) (left right : Array Int) : Array Int :=
  scatterRows c a left right (cells c a) (Array.replicate (cells c a) 0)

theorem scatterRow_size (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) :
    (scatterRow c a right i v n acc).size = acc.size := by
  exact GIR.descending_preserves
    (scatterRow c a right i v)
    (fun j xs => scatterStep xs (cellProduct c a i j) (v * arrayRead right j))
    (fun _ => rfl) (fun _ _ => rfl)
    (fun _ xs => xs.size = acc.size)
    (fun _ xs h => (scatterStep_size xs _ _).trans h) n acc rfl

theorem scatterRows_size (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) :
    (scatterRows c a left right n acc).size = acc.size := by
  exact GIR.descending_preserves
    (scatterRows c a left right)
    (fun i xs => scatterRow c a right i (arrayRead left i) (cells c a) xs)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun _ xs => xs.size = acc.size)
    (fun i xs h => (scatterRow_size c a right i (arrayRead left i) (cells c a) xs).trans h)
    n acc rfl

theorem scatter_size (c a : Nat) (left right : Array Int) : (scatter c a left right).size = cells c a := by
  simp [scatter, scatterRows_size]

/-- The exact signed readout uses the same remaining-work invariant as
the mass bound, with equality in place of inequality. -/
private theorem row_read (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) (k : Nat)
    (h : k < acc.size) :
    arrayRead (scatterRow c a right i v n acc) k = arrayRead acc k + v *
      cellSum n (fun j => arrayRead right j * (if cellProduct c a i j = some k then 1 else 0)) := by
  let budget := fun m => v * cellSum m (fun j =>
    arrayRead right j * (if cellProduct c a i j = some k then 1 else 0))
  have hp := GIR.descending_preserves
    (scatterRow c a right i v)
    (fun j xs => scatterStep xs (cellProduct c a i j) (v * arrayRead right j))
    (fun _ => rfl) (fun _ _ => rfl)
    (fun j xs => k < xs.size ∧ arrayRead xs k + budget j = arrayRead acc k + budget n)
    (by
      intro j xs hx
      refine ⟨by rw [scatterStep_size]; exact hx.1, ?_⟩
      rw [scatterStep_read _ _ _ _ hx.1]
      have he := hx.2
      dsimp [budget] at he ⊢
      simp only [cellSum, Int.mul_add] at he
      by_cases hj : cellProduct c a i j = some k <;> simp [hj] at he ⊢ <;> omega)
    n acc ⟨h,rfl⟩
  simpa [budget, cellSum] using hp.2

private theorem rows_read (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) (k : Nat)
    (h : k < acc.size) :
    arrayRead (scatterRows c a left right n acc) k = arrayRead acc k +
      cellSum n (fun i => arrayRead left i * cellSum (cells c a)
        (fun j => arrayRead right j * (if cellProduct c a i j = some k then 1 else 0))) := by
  let budget := fun m => cellSum m (fun i => arrayRead left i * cellSum (cells c a)
    (fun j => arrayRead right j * (if cellProduct c a i j = some k then 1 else 0)))
  have hp := GIR.descending_preserves
    (scatterRows c a left right)
    (fun i xs => scatterRow c a right i (arrayRead left i) (cells c a) xs)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun i xs => k < xs.size ∧ arrayRead xs k + budget i = arrayRead acc k + budget n)
    (by
      intro i xs hx
      refine ⟨by rw [scatterRow_size]; exact hx.1, ?_⟩
      rw [row_read _ _ _ _ _ _ _ _ hx.1]
      have he := hx.2
      dsimp [budget] at he ⊢
      simp only [cellSum] at he
      omega)
    n acc ⟨h,rfl⟩
  simpa [budget, cellSum] using hp.2

private theorem read_arrayTable (c a : Nat) (xs : Array Int) (i : Nat) (h : i < cells c a) :
    read c a (arrayTable c a xs) i = arrayRead xs i := by simp [read, h, arrayTable]

private theorem arrayRead_replicate_zero (n i : Nat) (h : i < n) :
    arrayRead (Array.replicate n 0) i = 0 := by
  unfold arrayRead
  rw [Array.getElem?_eq_getElem (by simpa using h), Array.getElem_replicate]
  rfl

/-- The actual mutable-array-style scatter agrees with the independently
proved gather specification, with no key or nonzero-coefficient invariant. -/
theorem scatter_correct (c a : Nat) (left right : Array Int) :
    arrayTable c a (scatter c a left right) = convolve c a (arrayTable c a left) (arrayTable c a right) := by
  funext k
  change arrayRead (scatter c a left right) k.val = convolve c a (arrayTable c a left) (arrayTable c a right) k
  unfold scatter convolve
  have hk : k.val < (Array.replicate (cells c a) (0 : Int)).size := by simp
  rw [rows_read c a left right (cells c a) _ k.val hk]
  rw [arrayRead_replicate_zero _ _ k.isLt, Int.zero_add]
  apply cellSum_congr
  intro i hi
  rw [read_arrayTable _ _ _ _ hi]
  apply congrArg (fun z => arrayRead left i * z)
  apply cellSum_congr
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
  have h := GIR.descending_preserves
    (countedRow c a right i v)
    (fun j (p : Array Int × Nat) =>
      (scatterStep p.1 (cellProduct c a i j) (v * arrayRead right j), p.2+1))
    (by intro p; cases p; rfl)
    (by intro j p; cases p; rfl)
    (fun j (p : Array Int × Nat) =>
      (scatterRow c a right i v j p.1, p.2+j) =
        (scatterRow c a right i v n acc, t+n))
    (by
      intro j p hp
      rcases p with ⟨xs,z⟩
      change (scatterRow c a right i v j
        (scatterStep xs (cellProduct c a i j) (v * arrayRead right j)), z+1+j) = _
      rw [show z+1+j = z+(j+1) by omega]
      exact hp)
    n (acc,t) rfl
  simpa only [scatterRow, Nat.add_zero] using h

theorem countedRows_eq (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) (t : Nat) :
    countedRows c a left right n (acc,t) = (scatterRows c a left right n acc, t+n*cells c a) := by
  have h := GIR.descending_preserves
    (countedRows c a left right)
    (fun i p => countedRow c a right i (arrayRead left i) (cells c a) p)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun i (p : Array Int × Nat) =>
      (scatterRows c a left right i p.1, p.2+i*cells c a) =
        (scatterRows c a left right n acc, t+n*cells c a))
    (by
      intro i p hp
      rcases p with ⟨xs,z⟩
      change (scatterRows c a left right i
        (countedRow c a right i (arrayRead left i) (cells c a) (xs,z)).1,
        (countedRow c a right i (arrayRead left i) (cells c a) (xs,z)).2+i*cells c a) = _
      rw [countedRow_eq]
      simp only [Prod.fst, Prod.snd]
      rw [show z+cells c a+i*cells c a = z+(i+1)*cells c a by
        rw [Nat.add_mul]; simp; omega]
      exact hp)
    n (acc,t) rfl
  simpa only [scatterRows, Nat.zero_mul, Nat.add_zero] using h

def countedScatter (c a : Nat) (left right : Array Int) : Array Int × Nat :=
  countedRows c a left right (cells c a) (Array.replicate (cells c a) 0,0)

/-- Exactly D² visits, including discarded pairs. This is not a bit cost. -/
theorem countedScatter_eq (c a : Nat) (left right : Array Int) :
    countedScatter c a left right = (scatter c a left right, cells c a * cells c a) := by
  simp [countedScatter, scatter, countedRows_eq]

/-- Directly accumulate projected sparse terms in a fixed array. -/
def scatterTerm (c a : Nat) (acc : Array Int) (t : Exponent × Int) : Array Int :=
  scatterStep acc ((project c a t.1).map (index c a)) t.2

/-- Successful targets are physically in range; no admitted update is lost. -/
theorem cellProduct_lt (c a i j k : Nat) (h : cellProduct c a i j = some k) : k < cells c a := by
  unfold cellProduct combine at h
  cases hp : project c a (List.zipWith (·+·) (decode c a i) (decode c a j)) with
  | none => simp [hp] at h
  | some p =>
    simp [hp] at h
    rw [← h]
    exact project_index_lt _ _ _ _ hp

/-- Allocate the fixed coefficient domain. -/
def zeroArray (c a : Nat) : Array Int := Array.replicate (cells c a) 0

def Refines (c a : Nat) (xs : Array Int) (p : Poly) : Prop :=
  xs.size = cells c a ∧ arrayTable c a xs = dense c a p

theorem zero_refines (c a : Nat) : Refines c a (zeroArray c a) [] := by
  refine ⟨by simp [zeroArray], ?_⟩
  funext k
  exact arrayRead_replicate_zero _ _ k.isLt

theorem term_refines (c a : Nat) (xs : Array Int) (p : Poly) (e : Exponent) (z : Int)
    (h : Refines c a xs p) : Refines c a (scatterTerm c a xs (e,z)) (insertTerm e z p) := by
  refine ⟨by rw [scatterTerm, scatterStep_size, h.1], ?_⟩
  funext k
  change arrayRead (scatterTerm c a xs (e,z)) k.val = observe (pull c a (fun j => if j = k.val then 1 else 0)) (insertTerm e z p)
  unfold scatterTerm
  rw [scatterStep_read _ _ _ _ (by rw [h.1]; exact k.isLt), observe_insert]
  have hv := congrFun h.2 k
  change arrayRead xs k.val = observe (pull c a (fun j => if j = k.val then 1 else 0)) p at hv
  rw [hv]
  cases hp : project c a e with
  | none => simp [hp, pull]
  | some r => by_cases hr : index c a r = k.val <;> simp [hp, pull, hr] <;> omega

def scalarArray (c a u : Nat) (z : Int) : Array Int :=
  scatterTerm c a (zeroArray c a) (List.replicate u 0,z)

theorem scalar_refines (c a u : Nat) (z : Int) : Refines c a (scalarArray c a u z) (scalar u z) :=
  term_refines _ _ _ _ _ _ (zero_refines c a)

def addArray (c a : Nat) (xs ys : Array Int) : Array Int :=
  Array.ofFn (n := cells c a) fun i => arrayRead xs i.val + arrayRead ys i.val

def negArray (c a : Nat) (xs : Array Int) : Array Int :=
  Array.ofFn (n := cells c a) fun i => -arrayRead xs i.val

private theorem arrayTable_ofFn (c a : Nat) (f : Table c a) : arrayTable c a (Array.ofFn f) = f := by
  funext i
  unfold arrayTable arrayRead
  rw [Array.getElem?_eq_getElem (by simp), Array.getElem_ofFn]
  rfl

theorem add_refines (c a : Nat) (xs ys : Array Int) (p q : Poly)
    (hp : Refines c a xs p) (hq : Refines c a ys q) : Refines c a (addArray c a xs ys) (add p q) := by
  refine ⟨by simp [addArray], ?_⟩
  unfold addArray
  rw [arrayTable_ofFn]
  funext i
  rw [dense_add]
  change arrayTable c a xs i + arrayTable c a ys i = _
  rw [hp.2, hq.2]

theorem neg_refines (c a : Nat) (xs : Array Int) (p : Poly)
    (hp : Refines c a xs p) : Refines c a (negArray c a xs) (neg p) := by
  refine ⟨by simp [negArray], ?_⟩
  unfold negArray
  rw [arrayTable_ofFn]
  funext i
  rw [dense_neg]
  exact congrArg Neg.neg (congrFun hp.2 i)

theorem mul_refines (c a : Nat) (xs ys : Array Int) (p q : Poly)
    (hp : Refines c a xs p) (hq : Refines c a ys q) : Refines c a (scatter c a xs ys) (mul p q) := by
  exact ⟨scatter_size _ _ _ _, by rw [scatter_correct, hp.2, hq.2, dense_mul]⟩

example : scatter 1 0 #[2,3] #[4,-2] = #[8,8] := by decide
example : scatter 1 0 #[0,3] #[0,-2] = #[0,0] := by decide
example : scatter 0 0 #[7] #[-3] = #[-21] := by decide
example : ([([3,2,0],7),([9,2,100],-7),([3,3],19)] : Poly).foldl
    (scatterTerm 2 1) (zeroArray 2 1) = Array.replicate 12 0 := by decide
example : (countedScatter 2 1 #[] #[]).2 = 144 := by decide
example : countedRow 1 0 #[4,-2] 0 3 2 (#[5,7],9) =
    (#[17,1],11) := by decide
example : countedRow 1 0 #[4,-2] 0 3 0 (#[5,7],9) =
    (#[5,7],9) := by decide

#print axioms scatter_size
#print axioms scatter_correct
#print axioms countedScatter_eq
#print axioms cellProduct_lt
#print axioms term_refines
#print axioms scalar_refines
#print axioms add_refines
#print axioms neg_refines
#print axioms mul_refines
/-- The actual array scatter operations form an interpretation of marked syntax. -/
def denseArrayAlgebra (c a : Nat) : MarkedAlgebra (Array Int) :=
  ⟨zeroArray c a, scalarArray c a,
    fun e z acc => scatterTerm c a acc (e,z),
    addArray c a, negArray c a, scatter c a⟩

theorem sparse_denseArray_interpretation (c a : Nat) :
    Interpretation sparseAlgebra (denseArrayAlgebra c a)
      (fun p xs => Refines c a xs p) := by
  constructor
  · exact zero_refines c a
  · exact scalar_refines c a
  · intro e z p xs h; exact term_refines c a xs p e z h
  · intro p xs q ys hp hq; exact add_refines c a xs ys p q hp hq
  · intro p xs h; exact neg_refines c a xs p h
  · intro p xs q ys hp hq; exact mul_refines c a xs ys p q hp hq

#print axioms sparse_denseArray_interpretation
end GIR.Algebra.OwnershipQuotient
