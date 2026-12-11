import GIR.Algebra.Polynomial

/-! Structural replay extracted from PolynomialOperations on milestone #8.
Counts insertion visits and fold transitions, not finite-machine bit steps. -/
namespace GIR.Complexity
open GIR.Algebra

/-- Same branches as insertTerm. One charge for an examined cons or
the terminal nil, including the cancellation branch. -/
def insertReceipt (e : Exponent) (c : Int) : Poly → Poly × Nat
  | [] => (if c == 0 then [] else [(e,c)], 1)
  | (f,v)::rest =>
    if e == f then (if c+v == 0 then rest else (e,c+v)::rest, 1)
    else
      let out := insertReceipt e c rest
      ((f,v)::out.1, out.2+1)

theorem insertReceipt_value (e : Exponent) (c : Int) (p : Poly) :
    (insertReceipt e c p).1 = insertTerm e c p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f <;> simp [insertReceipt,insertTerm,h,ih]

theorem insertReceipt_cost_le (e : Exponent) (c : Int) (p : Poly) :
    (insertReceipt e c p).2 ≤ p.length+1 := by
  induction p with
  | nil => simp [insertReceipt]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f
    · simp [insertReceipt,h]
    · simp only [insertReceipt,show (e == f) = false by simpa using h,
        Bool.false_eq_true,if_false,List.length_cons]
      omega

/-- Generic left fold over metered operations. Unlike a constant-cost
oracle, the bound theorem below carries an invariant on the accumulator. -/
def foldReceipt (step : C → A → C × Nat) : C → List A → C × Nat
  | acc, [] => (acc,0)
  | acc, x::xs =>
    let out := step acc x
    let rest := foldReceipt step out.1 xs
    (rest.1, out.2+1+rest.2)

theorem foldReceipt_value (step : C → A → C × Nat)
    (f : C → A → C) (h : ∀ a x, (step a x).1 = f a x)
    (acc : C) (xs : List A) :
    (foldReceipt step acc xs).1 = xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [foldReceipt,List.foldl_cons,ih,h]

theorem foldReceipt_invariant_cost (step : C → A → C × Nat)
    (Q : C → Prop) (B : Nat) (acc : C) (xs : List A)
    (ha : Q acc)
    (h : ∀ x ∈ xs, ∀ a, Q a → Q (step a x).1 ∧ (step a x).2 ≤ B) :
    Q (foldReceipt step acc xs).1 ∧
      (foldReceipt step acc xs).2 ≤ (B+1)*xs.length := by
  induction xs generalizing acc with
  | nil => simpa [foldReceipt] using ha
  | cons x xs ih =>
    have hh := h x (by simp) acc ha
    have ht := ih (step acc x).1 hh.1
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    constructor
    · exact ht.1
    · simp only [foldReceipt,List.length_cons,Nat.mul_succ]
      omega

def addReceipt (p q : Poly) : Poly × Nat :=
  foldReceipt (fun a t => insertReceipt t.1 t.2 a) p q

theorem addReceipt_value (p q : Poly) :
    (addReceipt p q).1 = add p q := by
  exact foldReceipt_value _ _ (fun a t => insertReceipt_value t.1 t.2 a) p q

/-- The structural meter uses the same signed pair update as the
unmetered product. One fold-transition charge is retained at each level. -/
abbrev productRowReceipt (ins : Exponent → Int → Poly → Poly × Nat)
    (e : Exponent) (c : Int) (q acc : Poly) : Poly × Nat :=
  foldReceipt (productStep ins e c) acc q

abbrev productRowsReceipt (ins : Exponent → Int → Poly → Poly × Nat)
    (p q acc : Poly) : Poly × Nat :=
  foldReceipt (fun b t => productRowReceipt ins t.1 t.2 q b) acc p

theorem productRowReceipt_value
    (ins : Exponent → Int → Poly → Poly × Nat)
    (f : Exponent → Int → Poly → Poly)
    (h : ∀ e z p, (ins e z p).1 = f e z p)
    (e : Exponent) (c : Int) (q acc : Poly) :
    (productRowReceipt ins e c q acc).1 = productRow f e c q acc :=
  foldReceipt_value _ _ (fun b t => h _ _ b) acc q

theorem productRowsReceipt_value
    (ins : Exponent → Int → Poly → Poly × Nat)
    (f : Exponent → Int → Poly → Poly)
    (h : ∀ e z p, (ins e z p).1 = f e z p)
    (p q acc : Poly) :
    (productRowsReceipt ins p q acc).1 = productRows f p q acc := by
  apply foldReceipt_value
  intro b t
  rcases t with ⟨e,c⟩
  exact productRowReceipt_value ins f h e c q b

def mulRowReceipt (e : Exponent) (c : Int) (q acc : Poly) : Poly × Nat :=
  productRowReceipt insertReceipt e c q acc

theorem mulRowReceipt_value (e : Exponent) (c : Int) (q acc : Poly) :
    (mulRowReceipt e c q acc).1 =
      q.foldl (fun a (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) a) acc :=
  productRowReceipt_value insertReceipt insertTerm insertReceipt_value e c q acc

def mulReceipt (p q : Poly) : Poly × Nat :=
  productRowsReceipt insertReceipt p q []

theorem mulReceipt_value (p q : Poly) :
    (mulReceipt p q).1 = mul p q :=
  productRowsReceipt_value insertReceipt insertTerm insertReceipt_value p q []

#print axioms productRowsReceipt_value
#print axioms insertReceipt_value
#print axioms foldReceipt_invariant_cost
#print axioms addReceipt_value
#print axioms mulReceipt_value
end GIR.Complexity
