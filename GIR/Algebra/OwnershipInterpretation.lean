import GIR.Algebra.OwnershipQuotient
import GIR.Algebra.Interpretation
import GIR.Algebra.CoefficientAlgebra
import GIR.Algebra.CoefficientOwner

namespace GIR.Algebra
open OwnershipQuotient (project combine project_add project_idem)

/-- Pull back a coefficient functional, with the discarded class worth zero. -/
def liftWeight (c a : Nat) (w : Exponent → Int) (e : Exponent) : Int :=
  match project c a e with
  | none => 0
  | some k => w k

def quotientInsert (c a : Nat) (e : Exponent) (v : Int) (p : Poly) : Poly :=
  match project c a e with
  | none => p
  | some k => insertTerm k v p

def quotientMul (c a : Nat) (p q : Poly) : Poly :=
  productRows (quotientInsert c a) p q []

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
  cases h : project c a e with
  | none => simp [quotientInsert,liftWeight,h]
  | some k =>
    simp [quotientInsert,h,observe_insert,liftWeight,project_idem c a e k h]

theorem quotientMul_observe (c a : Nat) (w : Exponent → Int) (p q : Poly) :
    observe (liftWeight c a w) (quotientMul c a p q) =
      observe (liftWeight c a w) (mul p q) := by
  unfold quotientMul productRows productRow productStep
  rw [observe_rows_of_insert (liftWeight c a w) (quotientInsert c a)
    (quotientInsert_observe c a w), observe_mul]
  simp [observe]

private def optionWeight (w : Exponent → Int) : Option Exponent → Int
  | none => 0
  | some e => w e

private theorem lift_right (c a : Nat) (w : Exponent → Int) (e f : Exponent) :
    liftWeight c a w (List.zipWith (·+·) e f) =
      liftWeight c a (fun k => optionWeight w (((project c a e).bind (fun p => combine c a p k)))) f := by
  unfold liftWeight
  rw [project_add]
  cases h : project c a f <;> cases he : project c a e <;> rfl

private theorem lift_left (c a : Nat) (w : Exponent → Int) (e f : Exponent) :
    liftWeight c a w (List.zipWith (·+·) e f) =
      liftWeight c a (fun k => optionWeight w (((project c a f).bind (combine c a k)))) e := by
  unfold liftWeight
  rw [project_add]
  cases h : project c a f <;> cases he : project c a e <;> rfl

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
    (match project c a e with
      | none => False
      | some k => firstEligibleAxisFrom c k j = some (j+a)) ↔
      firstEligibleAxisFrom c e j = some (j+a) := by
  induction a generalizing e j with
  | zero =>
    cases e with
    | nil => simp [project,firstEligibleAxisFrom]
    | cons d ds =>
      by_cases hd : d ≤ c
      · simp [project,firstEligibleAxisFrom,hd]
      · simp [project,firstEligibleAxisFrom,hd]
        intro h
        have hb := (firstEligibleAxisFrom_eq_some_bounds c ds (j+1) j h).1
        omega
  | succ a ih =>
    cases e with
    | nil => simp [project,firstEligibleAxisFrom]
    | cons d ds =>
      have hm : min (c+1) d ≤ c ↔ d ≤ c := by omega
      have hj : j+(a+1) = (j+1)+a := by omega
      have hn : j ≠ j+1+a := by omega
      have h := ih ds (j+1)
      cases ht : project c a ds <;>
        by_cases hd : d ≤ c <;>
        simp [project,ht,firstEligibleAxisFrom,hm,hd,hn,hj] at h ⊢ <;>
        (first | exact h | omega)

theorem liftWeight_owner (c a : Nat) (e : Exponent) :
    liftWeight c a (fun k => if owner c k == some a then 1 else 0) e =
      (if owner c e == some a then 1 else 0) := by
  have h := key_firstEligible c a e 0
  simp only [Nat.zero_add, ← owner_eq_firstEligibleAxisFrom] at h
  cases hk : project c a e with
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

#print axioms project_add
#print axioms sparse_owner_interpretation
#print axioms ownerEq_ownedSum
end GIR.Algebra
