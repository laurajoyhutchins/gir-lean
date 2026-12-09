import GIR.Algebra.Interpretation
import GIR.Algebra.CoefficientAlgebra
import GIR.Algebra.CoefficientOwner

namespace GIR.Algebra

/-- Keep the current coordinate, saturate earlier coordinates, forget later
ones. An absent or overweight current coordinate is absorbing zero. -/
def ownerKey (c : Nat) : Nat → Exponent → Option Exponent
  | _, [] => none
  | 0, d :: _ => if d ≤ c then some [d] else none
  | a+1, d :: ds => (ownerKey c a ds).map (min (c+1) d :: ·)

def keyMul (c a : Nat) (p q : Option Exponent) : Option Exponent :=
  match p, q with
  | some e, some f => ownerKey c a (List.zipWith (·+·) e f)
  | _, _ => none

private theorem saturate_add (k x y : Nat) :
    min k (min k x + min k y) = min k (x+y) := by omega

theorem ownerKey_mul (c a : Nat) (e f : Exponent) :
    ownerKey c a (List.zipWith (·+·) e f) =
      keyMul c a (ownerKey c a e) (ownerKey c a f) := by
  induction a generalizing e f with
  | zero =>
    cases e with
    | nil => cases f <;> rfl
    | cons x xs =>
      cases f with
      | nil => simp [ownerKey,keyMul]
      | cons y ys =>
        by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;>
          by_cases hxy : x+y ≤ c <;> simp [ownerKey,keyMul,hx,hy,hxy] <;> omega
  | succ a ih =>
    cases e with
    | nil => cases f <;> rfl
    | cons x xs =>
      cases f with
      | nil => simp [ownerKey,keyMul]
      | cons y ys =>
        have h := ih xs ys
        cases hx : ownerKey c a xs <;> cases hy : ownerKey c a ys <;>
          simp [ownerKey,keyMul,hx,hy] at h ⊢ <;> rw [h] <;>
          simp [saturate_add]

theorem ownerKey_idem (c a : Nat) (e k : Exponent) (h : ownerKey c a e = some k) :
    ownerKey c a k = some k := by
  induction a generalizing e k with
  | zero =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons d ds =>
      by_cases hd : d ≤ c <;> simp [ownerKey,hd] at h
      subst k
      simp [ownerKey,hd]
  | succ a ih =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons d ds =>
      cases ht : ownerKey c a ds with
      | none => simp [ownerKey,ht] at h
      | some t =>
        simp [ownerKey,ht] at h
        subst k
        simp [ownerKey,ih ds t ht]

/-- Pull back a coefficient functional, with the discarded class worth zero. -/
def liftWeight (c a : Nat) (w : Exponent → Int) (e : Exponent) : Int :=
  match ownerKey c a e with
  | none => 0
  | some k => w k

def quotientInsert (c a : Nat) (e : Exponent) (v : Int) (p : Poly) : Poly :=
  match ownerKey c a e with
  | none => p
  | some k => insertTerm k v p

def quotientMul (c a : Nat) (p q : Poly) : Poly :=
  p.foldl (fun acc (e,v) => q.foldl (fun b (f,z) =>
    quotientInsert c a (List.zipWith (·+·) e f) (v*z) b) acc) []

def ownerAlgebra (c a : Nat) : MarkedAlgebra Poly :=
  ⟨[], fun w z => quotientInsert c a (List.replicate w 0) z [],
    quotientInsert c a, add, neg, quotientMul c a⟩

/-- Equality for every projected observation. Allows arbitrary list order,
signed cancellation, and duplicate keys. -/
def OwnerEq (c a : Nat) (p q : Poly) : Prop :=
  ∀ w, observe (liftWeight c a w) p = observe (liftWeight c a w) q

theorem quotientInsert_observe (c a : Nat) (w : Exponent → Int)
    (e : Exponent) (v : Int) (p : Poly) :
    observe (liftWeight c a w) (quotientInsert c a e v p) =
      v * liftWeight c a w e + observe (liftWeight c a w) p := by
  cases h : ownerKey c a e with
  | none => simp [quotientInsert,liftWeight,h]
  | some k =>
    simp [quotientInsert,h,observe_insert,liftWeight,ownerKey_idem c a e k h]

private theorem quotientRow_observe (c a : Nat) (w : Exponent → Int)
    (e : Exponent) (v : Int) (q acc : Poly) :
    observe (liftWeight c a w) (q.foldl (fun b (f,z) =>
      quotientInsert c a (List.zipWith (·+·) e f) (v*z) b) acc) =
    observe (liftWeight c a w) acc + v * observe
      (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q := by
  induction q generalizing acc with
  | nil => simp [observe]
  | cons t q ih =>
    rcases t with ⟨f,z⟩
    simp only [List.foldl_cons,ih,quotientInsert_observe]
    change (v*z)*liftWeight c a w (List.zipWith (·+·) e f) + observe (liftWeight c a w) acc + v * observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q =
      observe (liftWeight c a w) acc + v*(z*liftWeight c a w (List.zipWith (·+·) e f) + observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q)
    rw [Int.mul_add,Int.mul_assoc]
    omega

private theorem quotientFold_observe (c a : Nat) (w : Exponent → Int)
    (p q acc : Poly) :
    observe (liftWeight c a w) (p.foldl (fun b (e,v) => q.foldl (fun d (f,z) =>
      quotientInsert c a (List.zipWith (·+·) e f) (v*z) d) b) acc) =
    observe (liftWeight c a w) acc + observe (fun e => observe
      (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q) p := by
  induction p generalizing acc with
  | nil => simp [observe]
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    simp only [List.foldl_cons,ih,quotientRow_observe]
    change observe (liftWeight c a w) acc + v*observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q + observe (fun e => observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q) p =
      observe (liftWeight c a w) acc + (v*observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q + observe (fun e => observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q) p)
    omega

theorem quotientMul_observe (c a : Nat) (w : Exponent → Int) (p q : Poly) :
    observe (liftWeight c a w) (quotientMul c a p q) =
      observe (liftWeight c a w) (mul p q) := by
  rw [quotientMul,quotientFold_observe,observe_mul]
  simp [observe]

private def optionWeight (w : Exponent → Int) : Option Exponent → Int
  | none => 0
  | some e => w e

private theorem lift_right (c a : Nat) (w : Exponent → Int) (e f : Exponent) :
    liftWeight c a w (List.zipWith (·+·) e f) =
      liftWeight c a (fun k => optionWeight w (keyMul c a (ownerKey c a e) (some k))) f := by
  unfold liftWeight
  rw [ownerKey_mul]
  cases h : ownerKey c a f <;> cases he : ownerKey c a e <;> rfl

private theorem lift_left (c a : Nat) (w : Exponent → Int) (e f : Exponent) :
    liftWeight c a w (List.zipWith (·+·) e f) =
      liftWeight c a (fun k => optionWeight w (keyMul c a (some k) (ownerKey c a f))) e := by
  unfold liftWeight
  rw [ownerKey_mul]
  cases h : ownerKey c a f <;> cases he : ownerKey c a e <;> rfl

theorem ownerEq_mul {c a : Nat} {p q r s : Poly} (hp : OwnerEq c a p q)
    (hr : OwnerEq c a r s) : OwnerEq c a (mul p r) (mul q s) := by
  intro w
  rw [observe_mul, observe_mul]
  calc
    _ = observe (fun e => observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) s) p := by
      apply observe_congr
      intro e
      simp only [lift_right c a w e]
      exact hr _
    _ = _ := by
      rw [observe_swap p s, observe_swap q s]
      apply observe_congr
      intro f
      simp only [lift_left c a w (f := f)]
      exact hp _

theorem sparse_owner_interpretation (c a : Nat) :
    Interpretation sparseAlgebra (ownerAlgebra c a) (OwnerEq c a) := by
  constructor
  · intro w; rfl
  · intro u z w
    change observe (liftWeight c a w) (scalar u z) =
      observe (liftWeight c a w) (quotientInsert c a (List.replicate u 0) z [])
    rw [observe_scalar, quotientInsert_observe]
    simp [observe]
  · intro e z p q hp w
    change observe (liftWeight c a w) (insertTerm e z p) =
      observe (liftWeight c a w) (quotientInsert c a e z q)
    rw [observe_insert, quotientInsert_observe, hp w]
  · intro p q r s hp hr w
    change observe (liftWeight c a w) (add p r) = observe (liftWeight c a w) (add q s)
    rw [observe_add, observe_add, hp w, hr w]
  · intro p q hp w
    change observe (liftWeight c a w) (neg p) = observe (liftWeight c a w) (neg q)
    rw [observe_neg, observe_neg, hp w]
  · intro p q r s hp hr w
    change observe (liftWeight c a w) (mul p r) = observe (liftWeight c a w) (quotientMul c a q s)
    rw [quotientMul_observe]
    exact ownerEq_mul hp hr w

private theorem key_firstEligible (c a : Nat) (e : Exponent) (j : Nat) :
    (match ownerKey c a e with
      | none => False
      | some k => firstEligibleAxisFrom c k j = some (j+a)) ↔
      firstEligibleAxisFrom c e j = some (j+a) := by
  induction a generalizing e j with
  | zero =>
    cases e with
    | nil => simp [ownerKey,firstEligibleAxisFrom]
    | cons d ds =>
      by_cases hd : d ≤ c
      · simp [ownerKey,firstEligibleAxisFrom,hd]
      · simp [ownerKey,firstEligibleAxisFrom,hd]
        intro h
        have hb := (firstEligibleAxisFrom_eq_some_bounds c ds (j+1) j h).1
        omega
  | succ a ih =>
    cases e with
    | nil => simp [ownerKey,firstEligibleAxisFrom]
    | cons d ds =>
      have hm : min (c+1) d ≤ c ↔ d ≤ c := by omega
      have hj : j+(a+1) = (j+1)+a := by omega
      have hn : j ≠ j+1+a := by omega
      have h := ih ds (j+1)
      cases ht : ownerKey c a ds <;>
        by_cases hd : d ≤ c <;>
        simp [ownerKey,ht,firstEligibleAxisFrom,hm,hd,hn,hj] at h ⊢ <;>
        (first | exact h | omega)

theorem liftWeight_owner (c a : Nat) (e : Exponent) :
    liftWeight c a (fun k => if owner c k == some a then 1 else 0) e =
      (if owner c e == some a then 1 else 0) := by
  have h := key_firstEligible c a e 0
  simp only [Nat.zero_add, ← owner_eq_firstEligibleAxisFrom] at h
  cases hk : ownerKey c a e with
  | none =>
    have hn : owner c e ≠ some a := by simpa [hk] using h.symm
    simp [liftWeight,hk,hn]
  | some k =>
    have he : owner c k = some a ↔ owner c e = some a := by simpa [hk] using h
    simp [liftWeight,hk,he]

theorem ownerEq_ownedSum {c a : Nat} {p q : Poly} (h : OwnerEq c a p q) :
    ownedSum c a p = ownedSum c a q := by
  rw [ownedSum_observe,ownedSum_observe]
  have h' := h (fun k => if owner c k == some a then 1 else 0)
  have hw : liftWeight c a (fun k => if owner c k == some a then 1 else 0) =
      (fun e => if owner c e == some a then 1 else 0) := funext (liftWeight_owner c a)
  rw [hw] at h'
  exact h'

#print axioms ownerKey_mul
#print axioms sparse_owner_interpretation
#print axioms ownerEq_ownedSum
end GIR.Algebra
