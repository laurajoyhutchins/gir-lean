import GIR.Algebra.Polynomial
import GIR.Foundations.FiniteSums

/-! Observational coefficient semantics of the actual sparse polynomial
    representation. Equality means equality of coefficients, not list order. -/
namespace GIR.Algebra

/-- Evaluate an arbitrary integer-linear functional on the stored coefficients. -/
def observe (w : Exponent → Int) (p : Poly) : Int :=
  (p.map fun (e,c) => c*w e).sum

def coeff (p : Poly) (e : Exponent) : Int :=
  observe (fun f => if f = e then 1 else 0) p

def PolyEq (p q : Poly) : Prop := ∀ w, observe w p = observe w q

theorem observe_insert (w : Exponent → Int) (e : Exponent) (c : Int) (p : Poly) :
    observe w (insertTerm e c p) = c*w e + observe w p := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm,observe,h]
  | cons a p ih =>
    rcases a with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0
      · have hm := congrArg (fun z : Int => z*w e) hz
        rw [Int.add_mul,Int.zero_mul] at hm
        simp [insertTerm,observe,hz]
        omega
      · simp [insertTerm,observe,hz,Int.add_mul]
        omega
    · simp [insertTerm,observe,h] at *
      rw [ih]
      omega

theorem observe_add (w : Exponent → Int) (p q : Poly) :
    observe w (add p q) = observe w p + observe w q := by
  unfold add
  exact GIR.ResourceAlgebra.foldl_observe_sum q _ (fun t => t.2*w t.1)
    (observe w) p (fun t _ acc => by
      rcases t with ⟨e,c⟩
      simpa only [Int.add_comm] using observe_insert w e c acc)

theorem observe_neg (w : Exponent → Int) (p : Poly) :
    observe w (neg p) = -observe w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    change (-c)*w e + observe w (neg p) = -(c*w e + observe w p)
    rw [ih,Int.neg_mul]
    omega

theorem observe_scalar (w : Exponent → Int) (u : Nat) (z : Int) :
    observe w (scalar u z) = z*w (List.replicate u 0) := by
  rw [scalar,observe_insert]
  simp [observe]

/-- Signed readout of a row for any insertion preserving the chosen observation. -/
theorem observe_row_of_insert (w : Exponent → Int)
    (ins : Exponent → Int → Poly → Poly)
    (hins : ∀ e z p, observe w (ins e z p) = z*w e + observe w p)
    (e : Exponent)
    (c : Int) (q acc : Poly) :
    observe w (q.foldl (fun a (f,v) =>
      ins (List.zipWith (·+·) e f) (c*v) a) acc) =
      observe w acc + c*observe (fun f => w (List.zipWith (·+·) e f)) q := by
  induction q generalizing acc with
  | nil => simp [observe]
  | cons a q ih =>
    rcases a with ⟨f,v⟩
    simp only [List.foldl_cons,ih,hins]
    change (c*v)*w (List.zipWith (·+·) e f)+observe w acc+
      c*observe (fun f => w (List.zipWith (·+·) e f)) q =
        observe w acc+c*(v*w (List.zipWith (·+·) e f)+
          observe (fun f => w (List.zipWith (·+·) e f)) q)
    rw [Int.mul_add,Int.mul_assoc]
    omega

/-- Readout of all completed rows, with an arbitrary initial accumulator. -/
theorem observe_rows_of_insert (w : Exponent → Int)
    (ins : Exponent → Int → Poly → Poly)
    (hins : ∀ e z p, observe w (ins e z p) = z*w e + observe w p)
    (p q acc : Poly) :
    observe w (p.foldl (fun a (e,c) => q.foldl
      (fun b (f,v) => ins (List.zipWith (·+·) e f) (c*v) b) a) acc) =
      observe w acc + observe (fun e => observe
        (fun f => w (List.zipWith (·+·) e f)) q) p := by
  exact GIR.ResourceAlgebra.foldl_observe_sum p _
    (fun t => t.2 * observe (fun f => w (List.zipWith (·+·) t.1 f)) q)
    (observe w) acc (fun t _ a => by
      rcases t with ⟨e,c⟩
      exact observe_row_of_insert w ins hins e c q a)

/-- The actual multiply implements coefficient convolution for every
    test functional, even when terms cancel or input keys are repeated. -/
theorem observe_mul (w : Exponent → Int) (p q : Poly) :
    observe w (mul p q) =
      observe (fun e => observe (fun f => w (List.zipWith (·+·) e f)) q) p := by
  unfold mul productRows productRow productStep
  rw [observe_rows_of_insert w insertTerm (observe_insert w)]
  simp [observe]

theorem coeff_mul (p q : Poly) (e : Exponent) :
    coeff (mul p q) e =
      (p.map fun (f,c) => c*((q.map fun (h,v) =>
        v*(if List.zipWith (·+·) f h = e then 1 else 0)).sum)).sum := by
  unfold coeff
  rw [observe_mul]
  rfl

theorem polyEq_refl (p : Poly) : PolyEq p p := fun _ => rfl
theorem polyEq_symm {p q : Poly} (h : PolyEq p q) : PolyEq q p := fun w => (h w).symm
theorem polyEq_trans {p q r : Poly} (h : PolyEq p q) (h' : PolyEq q r) :
    PolyEq p r := fun w => (h w).trans (h' w)

theorem polyEq_coeff {p q : Poly} (h : PolyEq p q) (e : Exponent) :
    coeff p e = coeff q e := h _

theorem observe_congr (p : Poly) (f g : Exponent → Int) (h : ∀ e, f e = g e) :
    observe f p = observe g p := by
  exact congrArg (fun w => observe w p) (funext h)

theorem observe_weight_add (p : Poly) (f g : Exponent → Int) :
    observe (fun e => f e+g e) p = observe f p+observe g p := by
  unfold observe
  simpa only [Int.mul_add] using GIR.FiniteSums.sum_map_add p
    (fun t => t.2 * f t.1) (fun t => t.2 * g t.1)

theorem observe_weight_mul (p : Poly) (f : Exponent → Int) (c : Int) :
    observe (fun e => c*f e) p = c*observe f p := by
  induction p with
  | nil => simp [observe]
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    change v*(c*f e)+observe (fun e => c*f e) p =
      c*(v*f e+observe f p)
    rw [ih,Int.mul_add]
    have he : v*(c*f e) = c*(v*f e) := by ac_rfl
    rw [he]

theorem polyEq_add {p q r s : Poly} (h : PolyEq p q) (h' : PolyEq r s) :
    PolyEq (add p r) (add q s) := by
  intro w
  rw [observe_add,observe_add,h w,h' w]

theorem polyEq_mul {p q r s : Poly} (h : PolyEq p q) (h' : PolyEq r s) :
    PolyEq (mul p r) (mul q s) := by
  intro w
  rw [observe_mul,observe_mul,h]
  apply observe_congr
  intro e
  exact h' _

/-- Negation respects semantic coefficient equality. -/
theorem polyEq_neg {p q : Poly} (h : PolyEq p q) : PolyEq (neg p) (neg q) := by
  intro w
  rw [observe_neg, observe_neg, h w]

theorem polyEq_add_comm (p q : Poly) : PolyEq (add p q) (add q p) := by
  intro w
  simp only [observe_add,Int.add_comm]

theorem polyEq_add_assoc (p q r : Poly) :
    PolyEq (add (add p q) r) (add p (add q r)) := by
  intro w
  simp only [observe_add,Int.add_assoc]

theorem polyEq_mul_add (p q r : Poly) :
    PolyEq (mul p (add q r)) (add (mul p q) (mul p r)) := by
  intro w
  simp only [observe_mul,observe_add]
  exact observe_weight_add _ _ _

theorem polyEq_add_mul (p q r : Poly) :
    PolyEq (mul (add p q) r) (add (mul p r) (mul q r)) := by
  intro w
  simp only [observe_mul,observe_add]

private theorem zip_add_comm (e f : Exponent) :
    List.zipWith (·+·) e f = List.zipWith (·+·) f e := by
  induction e generalizing f with
  | nil => cases f <;> rfl
  | cons a e ih => cases f <;> simp [ih,Nat.add_comm]

private theorem zip_add_assoc (e f h : Exponent) :
    List.zipWith (·+·) (List.zipWith (·+·) e f) h =
      List.zipWith (·+·) e (List.zipWith (·+·) f h) := by
  induction e generalizing f h with
  | nil => cases f <;> cases h <;> rfl
  | cons a e ih => cases f <;> cases h <;> simp [ih,Nat.add_assoc]

/-- Fubini for the exact signed coefficient sums. -/
theorem observe_swap (p q : Poly) (w : Exponent → Exponent → Int) :
    observe (fun e => observe (w e) q) p =
      observe (fun f => observe (fun e => w e f) p) q := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons t q ih => simp [observe] at * <;> omega
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change c*observe (w e) q+observe (fun e => observe (w e) q) p =
      observe (fun f => c*w e f+observe (fun e => w e f) p) q
    rw [observe_weight_add,observe_weight_mul,ih]

theorem polyEq_mul_comm (p q : Poly) : PolyEq (mul p q) (mul q p) := by
  intro w
  rw [observe_mul,observe_mul,observe_swap]
  apply observe_congr
  intro f
  apply observe_congr
  intro e
  rw [zip_add_comm]

theorem polyEq_mul_assoc (p q r : Poly) :
    PolyEq (mul (mul p q) r) (mul p (mul q r)) := by
  intro w
  simp only [observe_mul]
  apply observe_congr
  intro e
  apply observe_congr
  intro f
  apply observe_congr
  intro h
  rw [zip_add_assoc]

/-- Proof-only coefficient classes. Raw list multiplication has no common
unit across arbitrary exponent widths; the quotient therefore carries the
associative and commutative operations, not a spurious ring instance. -/
def coefficientSetoid : Setoid Poly where
  r := PolyEq
  iseqv := ⟨polyEq_refl, polyEq_symm, polyEq_trans⟩

abbrev CoefficientClass := Quotient coefficientSetoid

def coefficientClass (p : Poly) : CoefficientClass := Quotient.mk _ p

theorem coefficientClass_eq_iff (p q : Poly) :
    coefficientClass p = coefficientClass q ↔ PolyEq p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := coefficientSetoid) h⟩

instance : Mul CoefficientClass where
  mul x y := Quotient.liftOn₂ x y (fun p q => coefficientClass (mul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (polyEq_mul hp hq))

instance : Add CoefficientClass where
  add x y := Quotient.liftOn₂ x y (fun p q => coefficientClass (add p q))
    (fun _ _ _ _ hp hq => Quotient.sound (polyEq_add hp hq))

instance : Neg CoefficientClass where
  neg x := Quotient.liftOn x (fun p => coefficientClass (neg p))
    (fun _ _ hp => Quotient.sound (polyEq_neg hp))

/-- Every coefficient observation factors through the same semantic quotient.
This is a linear readout, not in general a multiplicative homomorphism. -/
def classObserve (w : Exponent → Int) (x : CoefficientClass) : Int :=
  Quotient.liftOn x (observe w) (fun _ _ hp => hp w)

@[simp] theorem classObserve_mk (w : Exponent → Int) (p : Poly) :
    classObserve w (coefficientClass p) = observe w p := rfl

theorem classObserve_add (w : Exponent → Int) (x y : CoefficientClass) :
    classObserve w (x + y) = classObserve w x + classObserve w y :=
  Quotient.inductionOn₂ x y (fun p q => observe_add w p q)

theorem classObserve_neg (w : Exponent → Int) (x : CoefficientClass) :
    classObserve w (-x) = -classObserve w x :=
  Quotient.inductionOn x (fun p => observe_neg w p)

@[simp] theorem coefficientClass_neg (p : Poly) :
    coefficientClass (neg p) = -coefficientClass p := rfl

@[simp] theorem coefficientClass_mul (p q : Poly) :
    coefficientClass (mul p q) = coefficientClass p * coefficientClass q := rfl

@[simp] theorem coefficientClass_add (p q : Poly) :
    coefficientClass (add p q) = coefficientClass p + coefficientClass q := rfl

instance : Std.Associative (fun x y : CoefficientClass => x * y) where
  assoc x y z := Quotient.inductionOn₃ x y z
    (fun p q r => Quotient.sound (polyEq_mul_assoc p q r))

instance : Std.Commutative (fun x y : CoefficientClass => x * y) where
  comm x y := Quotient.inductionOn₂ x y
    (fun p q => Quotient.sound (polyEq_mul_comm p q))

instance : Std.Associative (fun x y : CoefficientClass => x + y) where
  assoc x y z := Quotient.inductionOn₃ x y z
    (fun p q r => Quotient.sound (polyEq_add_assoc p q r))

instance : Std.Commutative (fun x y : CoefficientClass => x + y) where
  comm x y := Quotient.inductionOn₂ x y
    (fun p q => Quotient.sound (polyEq_add_comm p q))

/-- Distributivity holds without assuming equal exponent widths. -/
theorem coefficientClass_mul_add (x y z : CoefficientClass) :
    x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z (fun p q r => Quotient.sound (polyEq_mul_add p q r))

/-- The physical list fold maps to the ordinary multiplicative fold on
coefficient classes; this is a proof bridge, not an execution backend. -/
theorem coefficientClass_foldl_mul (ps : List Poly) (p : Poly) :
    coefficientClass (ps.foldl mul p) =
      (ps.map coefficientClass).foldl (· * ·) (coefficientClass p) :=
  (List.foldl_map_hom (fun x y => (coefficientClass_mul x y).symm)).symm

theorem coefficientClass_foldl_add (ps : List Poly) (p : Poly) :
    coefficientClass (ps.foldl add p) =
      (ps.map coefficientClass).foldl (· + ·) (coefficientClass p) :=
  (List.foldl_map_hom (fun x y => (coefficientClass_add x y).symm)).symm

/-- Congruence of the finite product in the semantic coefficient algebra.
No width or unit assumption is needed for a common initial accumulator. -/
theorem polyEq_foldl_mul_map (xs : List α) (f g : α → Poly)
    (h : ∀ x ∈ xs, PolyEq (f x) (g x)) (p q : Poly) (hp : PolyEq p q) :
    PolyEq ((xs.map f).foldl mul p) ((xs.map g).foldl mul q) := by
  apply (coefficientClass_eq_iff _ _).mp
  rw [coefficientClass_foldl_mul, coefficientClass_foldl_mul,
    (coefficientClass_eq_iff _ _).mpr hp]
  have he : (xs.map f).map coefficientClass = (xs.map g).map coefficientClass := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (coefficientClass_eq_iff _ _).mpr (h x hx)
  rw [he]

/-- Congruence of the finite sum in the semantic coefficient algebra. -/
theorem polyEq_sumPolys_map (xs : List α) (f g : α → Poly)
    (h : ∀ x ∈ xs, PolyEq (f x) (g x)) :
    PolyEq (sumPolys (xs.map f)) (sumPolys (xs.map g)) := by
  apply (coefficientClass_eq_iff _ _).mp
  unfold sumPolys
  rw [coefficientClass_foldl_add, coefficientClass_foldl_add]
  have he : (xs.map f).map coefficientClass = (xs.map g).map coefficientClass := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (coefficientClass_eq_iff _ _).mpr (h x hx)
  rw [he]

/-- The exact contract reduction is a linear functional of the product;
    its value is invariant under coefficient-preserving rewrites. -/
def ownedSum (cap axis : Nat) (p : Poly) : Int :=
  ((p.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

theorem ownedSum_observe (cap axis : Nat) (p : Poly) :
    ownedSum cap axis p = observe (fun e => if owner cap e == some axis then 1 else 0) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    by_cases h : owner cap e = some axis <;>
      simp [ownedSum,observe,h] at * <;> omega

theorem ownedSum_congr (cap axis : Nat) {p q : Poly} (h : PolyEq p q) :
    ownedSum cap axis p = ownedSum cap axis q := by
  rw [ownedSum_observe,ownedSum_observe]
  exact congrArg (classObserve (fun e => if owner cap e == some axis then 1 else 0))
    ((coefficientClass_eq_iff p q).mpr h)


#print axioms observe_insert
#print axioms observe_add
#print axioms observe_neg
#print axioms observe_scalar
#print axioms observe_mul
#print axioms coeff_mul
#print axioms polyEq_add
#print axioms polyEq_mul
#print axioms polyEq_mul_add
#print axioms polyEq_add_mul
#print axioms polyEq_mul_comm
#print axioms polyEq_mul_assoc
#print axioms classObserve
#print axioms classObserve_add
#print axioms polyEq_foldl_mul_map
#print axioms polyEq_sumPolys_map
#print axioms ownedSum_congr

end GIR.Algebra
