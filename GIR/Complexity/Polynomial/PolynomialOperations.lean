import GIR.Complexity.Polynomial.ProductAccounting
import GIR.Algebra.PolynomialSupport
import Lean.Elab.Tactic.Omega

/-! Exact replay of the physical sparse-list insertion and nested product
loops. The receipt counts visited insertion nodes and fold transitions.
It does not count Nat/Int arithmetic, comparisons or allocation in bits.
The finite-universe invariant is maintained at every insertion prefix. -/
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

def PhysicalWithin (K : Finset Exponent) (p : Poly) : Prop :=
  (keys p).Nodup ∧ KeysWithin (fun e => e ∈ K) p

theorem physicalWithin_empty (K : Finset Exponent) :
    PhysicalWithin K [] := by simp [PhysicalWithin,keys,KeysWithin]

theorem insertReceipt_invariant_cost (K : Finset Exponent)
    (p : Poly) (e : Exponent) (c : Int)
    (hp : PhysicalWithin K p) (he : e ∈ K) :
    PhysicalWithin K (insertReceipt e c p).1 ∧
      (insertReceipt e c p).2 ≤ K.card+1 := by
  constructor
  · rw [insertReceipt_value]
    exact ⟨keys_insert_nodup _ _ _ hp.1,
      keysWithin_insert _ _ _ _ he hp.2⟩
  · exact (insertReceipt_cost_le _ _ _).trans
      (Nat.add_le_add_right (support_length_le p K hp.1 hp.2) 1)

def addReceipt (p q : Poly) : Poly × Nat :=
  foldReceipt (fun a t => insertReceipt t.1 t.2 a) p q

theorem addReceipt_value (p q : Poly) :
    (addReceipt p q).1 = add p q := by
  exact foldReceipt_value _ _ (fun a t => insertReceipt_value t.1 t.2 a) p q

theorem addReceipt_cost_le (K : Finset Exponent) (p q : Poly)
    (hp : PhysicalWithin K p)
    (hq : KeysWithin (fun e => e ∈ K) q) :
    PhysicalWithin K (addReceipt p q).1 ∧
      (addReceipt p q).2 ≤ (K.card+2)*q.length := by
  unfold addReceipt
  exact foldReceipt_invariant_cost _ (PhysicalWithin K) (K.card+1) p q hp
    (fun t ht a ha => insertReceipt_invariant_cost K a t.1 t.2 ha
      (hq _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))

/-- One row of the actual multiplication fold. The coordinate addition
and coefficient multiplication are the original unmetered operations;
this receipt bounds the number of occasions on which they execute. -/
def mulRowReceipt (e : Exponent) (c : Int) (q acc : Poly) : Poly × Nat :=
  foldReceipt (fun a t => insertReceipt (List.zipWith (·+·) e t.1) (c*t.2) a) acc q

theorem mulRowReceipt_value (e : Exponent) (c : Int) (q acc : Poly) :
    (mulRowReceipt e c q acc).1 =
      q.foldl (fun a (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) a) acc :=
  foldReceipt_value _ _ (fun a t => insertReceipt_value _ _ _) acc q

theorem mulRowReceipt_cost_le (K : Finset Exponent) (e : Exponent)
    (c : Int) (q acc : Poly) (ha : PhysicalWithin K acc)
    (h : ∀ f ∈ keys q, List.zipWith (·+·) e f ∈ K) :
    PhysicalWithin K (mulRowReceipt e c q acc).1 ∧
      (mulRowReceipt e c q acc).2 ≤ (K.card+2)*q.length := by
  unfold mulRowReceipt
  exact foldReceipt_invariant_cost _ (PhysicalWithin K) (K.card+1) acc q ha
    (fun t ht a hacc => insertReceipt_invariant_cost K a _ _ hacc
      (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))

def mulReceipt (p q : Poly) : Poly × Nat :=
  foldReceipt (fun a t => mulRowReceipt t.1 t.2 q a) [] p

theorem mulReceipt_value (p q : Poly) :
    (mulReceipt p q).1 = mul p q := by
  unfold mulReceipt mul
  apply foldReceipt_value
  intro a t
  rcases t with ⟨e,c⟩
  exact mulRowReceipt_value e c q a

/-- Physical loop bound for all intermediate rows, including cancellation.
It is polynomial in the finite universe cardinality and input lengths. -/
theorem mulReceipt_cost_le (K : Finset Exponent) (p q : Poly)
    (h : ∀ e ∈ keys p, ∀ f ∈ keys q, List.zipWith (·+·) e f ∈ K) :
    PhysicalWithin K (mulReceipt p q).1 ∧
      (mulReceipt p q).2 ≤ ((K.card+2)*q.length+1)*p.length := by
  unfold mulReceipt
  exact foldReceipt_invariant_cost _ (PhysicalWithin K) ((K.card+2)*q.length) [] p
    (physicalWithin_empty K)
    (fun t ht a ha => mulRowReceipt_cost_le K t.1 t.2 q a ha
      (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)))

/-- The recovered bounded-key universe makes the per-multiplication
list-operation bound explicit in the physical dimensions. -/
theorem mulReceipt_bounded_cost (u D E : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p)
    (hq : KeysWithin (BoundedKey u E) q) :
    (mulReceipt p q).2 ≤ (((D+E+1)^u+2)*q.length+1)*p.length := by
  let K := boundedUniverse u (D+E)
  have h := mulReceipt_cost_le K p q
    (fun e he f hf => boundedKey_mem_universe _ _ _
      (boundedKey_zip u D E e f (hp e he) (hq f hf)))
  have hk : K.card ≤ (D+E+1)^u := boundedUniverse_card_le _ _
  exact h.2.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 2)) 1))

example : insertReceipt [1] (-3) [([0],1),([1],3)] = ([([0],1)],2) := by decide
example : (mulReceipt [([0],1),([1],1)] [([0],1),([1],-1)]).1 =
    mul [([0],1),([1],1)] [([0],1),([1],-1)] := by decide

#print axioms insertReceipt_value
#print axioms insertReceipt_cost_le
#print axioms foldReceipt_value
#print axioms foldReceipt_invariant_cost
#print axioms insertReceipt_invariant_cost
#print axioms addReceipt_value
#print axioms addReceipt_cost_le
#print axioms mulRowReceipt_value
#print axioms mulRowReceipt_cost_le
#print axioms mulReceipt_value
#print axioms mulReceipt_cost_le
#print axioms mulReceipt_bounded_cost
end GIR.Complexity
