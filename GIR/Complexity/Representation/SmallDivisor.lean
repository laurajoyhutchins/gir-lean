import GIR.Complexity.Representation.StorageAccounting
import GIR.Complexity.Geography.CoefficientWork

/-! Binary long division by a positive unary divisor. In the retrieval
binomial recurrence the divisor is at most the mask width. The data loop
uses only finite-alphabet list constructors, not native Nat division.
The receipt charges inspected unary cells and dividend bits, not a
compiled finite-machine trace or the construction of its input words. -/
namespace GIR.Complexity.SmallDivisor
open GIR.Complexity GIR.RobustRetrieval

/-- Cancel one token from each operand until the divisor is exhausted. -/
def cancel : List Unit → List Unit → Option (List Unit)
  | xs, [] => some xs
  | [], _::_ => none
  | _::xs, _::ys => cancel xs ys

theorem cancel_none (xs ys : List Unit) : cancel xs ys = none ↔ xs.length < ys.length := by
  induction ys generalizing xs with
  | nil => simp [cancel]
  | cons y ys ih => cases xs <;> simp [cancel, ih]

theorem cancel_some (xs ys zs : List Unit) (h : cancel xs ys = some zs) :
    xs.length = ys.length + zs.length := by
  induction ys generalizing xs with
  | nil => simp [cancel] at h; subst zs; simp
  | cons y ys ih =>
    cases xs with
    | nil => simp [cancel] at h
    | cons x xs =>
      have he := ih xs h
      simp only [List.length_cons]
      omega

/-- Number of paired cancellation calls, including the terminating call. -/
def cancelVisits : List Unit → List Unit → Nat
  | _::xs, _::ys => cancelVisits xs ys + 1
  | _, _ => 1

theorem cancelVisits_le (xs ys : List Unit) : cancelVisits xs ys ≤ ys.length+1 := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [cancelVisits]
  | cons y ys ih => cases xs <;> simp [cancelVisits, ih]

def twicePlus (b : Bool) (r : List Unit) : List Unit :=
  if b then () :: (r ++ r) else r ++ r

theorem twicePlus_length (b : Bool) (r : List Unit) :
    (twicePlus b r).length = (if b then 1 else 0) + 2*r.length := by
  cases b <;> simp [twicePlus] <;> omega

/-- Data-only division. Recursion consumes one bit per invocation; unary
cancellation has no numeric division, multiplication or comparison. -/
def divideWord (den : List Unit) : List Bool → List Bool × List Unit
  | [] => ([],[])
  | b::bs =>
    let out := divideWord den bs
    let r := twicePlus b out.2
    match cancel r den with
    | none => (false::out.1,r)
    | some rem => (true::out.1,rem)

structure Receipt where
  quotient : List Bool
  remainder : List Unit
  visits : Nat
  deriving DecidableEq, Repr

/-- Recurse to the most significant bit first; the returned quotient stays
little-endian. The remainder uses fewer tokens than the divisor. Charge
one dividend-bit visit, one append traversal and the cancellation scan. -/
def divide (den : List Unit) : List Bool → Receipt
  | [] => ⟨[],[],0⟩
  | b::bs =>
    let out := divide den bs
    let r := twicePlus b out.remainder
    let cost := out.visits + 1 + out.remainder.length + cancelVisits r den
    match cancel r den with
    | none => ⟨false::out.quotient,r,cost⟩
    | some rem => ⟨true::out.quotient,rem,cost⟩

theorem divide_projection (den : List Unit) (xs : List Bool) :
    ((divide den xs).quotient,(divide den xs).remainder) = divideWord den xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    unfold divide divideWord
    rw [← ih]
    dsimp only
    split <;> rfl

theorem divide_spec (den : List Unit) (xs : List Bool) (h : 0 < den.length) :
    let out := divide den xs
    decodeCoord xs = decodeCoord out.quotient * den.length + out.remainder.length ∧
      out.remainder.length < den.length ∧ out.quotient.length = xs.length ∧
      out.visits ≤ xs.length*(2*den.length+1) := by
  induction xs with
  | nil => simp [divide,decodeCoord,h]
  | cons b bs ih =>
    dsimp only at ih
    let out := divide den bs
    let r := twicePlus b out.remainder
    have h₁ : decodeCoord bs = decodeCoord out.quotient * den.length + out.remainder.length := ih.1
    have h₂ : out.remainder.length < den.length := ih.2.1
    have h₃ : out.quotient.length = bs.length := ih.2.2.1
    have h₄ : out.visits ≤ bs.length*(2*den.length+1) := ih.2.2.2
    have hr : r.length = (if b then 1 else 0) + 2*out.remainder.length := twicePlus_length b _
    have hc := cancelVisits_le r den
    have hv : out.visits+1+out.remainder.length+cancelVisits r den ≤
        (bs.length+1)*(2*den.length+1) := by
      rw [Nat.add_mul]
      simp only [Nat.one_mul]
      omega
    change let v : Receipt := match cancel r den with
      | none => ⟨false::out.quotient,r,out.visits+1+out.remainder.length+cancelVisits r den⟩
      | some rem => ⟨true::out.quotient,rem,out.visits+1+out.remainder.length+cancelVisits r den⟩
      ; decodeCoord (b::bs) = decodeCoord v.quotient * den.length + v.remainder.length ∧
        v.remainder.length < den.length ∧ v.quotient.length = (b::bs).length ∧
        v.visits ≤ (b::bs).length*(2*den.length+1)
    cases he : cancel r den with
    | none =>
      have hn := (cancel_none r den).mp he
      simp only [decodeCoord,List.length_cons, Bool.false_eq_true, ite_false,Nat.zero_add]
      refine ⟨?_,hn,by omega,hv⟩
      rw [Nat.mul_assoc]
      omega
    | some rem =>
      have hm := cancel_some r den rem he
      simp only [decodeCoord,List.length_cons,ite_true]
      refine ⟨?_,?_,by omega,hv⟩
      · rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega
      · cases b <;> simp at hr <;> omega

/-- Quotient and remainder correspond to natural division, including
nonexact inputs. Zero divisors are deliberately outside the contract. -/
theorem divide_value (den : List Unit) (xs : List Bool) (h : 0 < den.length) :
    decodeCoord (divide den xs).quotient = decodeCoord xs / den.length ∧
      (divide den xs).remainder.length = decodeCoord xs % den.length := by
  have hs := divide_spec den xs h
  dsimp only at hs
  obtain ⟨hq,hr,_,_⟩ := hs
  have hd : decodeCoord xs / den.length = decodeCoord (divide den xs).quotient := by
    rw [hq, Nat.mul_comm (decodeCoord (divide den xs).quotient) den.length, Nat.mul_add_div h, Nat.div_eq_of_lt hr, Nat.add_zero]
  exact ⟨hd.symm, by rw [hq, Nat.mul_comm (decodeCoord (divide den xs).quotient) den.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

/-- The actual consecutive binomial step always divides exactly. Its input
is the product of the current coefficient and n-j; the multiplication
and encoding are separate producer obligations. -/
theorem binomial_division (n j : Nat) (den : List Unit) (xs : List Bool)
    (hd : den.length = j+1)
    (hx : decodeCoord xs = (statsRun n j).1*(n-j)) :
    decodeCoord (divideWord den xs).1 = (statsRun n (j+1)).1 ∧
      (divideWord den xs).2 = [] := by
  have hpos : 0 < den.length := by omega
  have h := divide_value den xs hpos
  rw [hx, hd, statsRun_correct, ← adjacent n j] at h
  rw [Nat.mul_div_cancel _ (by omega : 0 < j+1), Nat.mul_mod_left] at h
  rw [← divide_projection, statsRun_correct]
  exact ⟨h.1, List.length_eq_zero_iff.mp h.2⟩

/-- Polynomial local receipt on the in-range binomial step, provided its
binary product has the stated width. -/
theorem binomial_division_cost (n j : Nat) (den : List Unit) (xs : List Bool)
    (hj : j < n) (hd : den.length = j+1) (hw : xs.length ≤ 2*n+1) :
    (divide den xs).visits ≤ (2*n+1)*(2*n+1) := by
  have h := divide_spec den xs (by omega : 0 < den.length)
  dsimp only at h
  exact Nat.le_trans h.2.2.2 (Nat.mul_le_mul hw (by omega))

/-- A width envelope for the multiply-before-divide numerator, not
merely the finished coefficient. -/
theorem binomial_numerator_lt (n j : Nat) :
    (statsRun n j).1*(n-j) < 2^(2*n+1) := by
  have hn : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp := Nat.two_pow_pos n
      rw [Nat.pow_succ]
      omega
  have hm := Nat.mul_le_mul (statsRun_bounds n j).1 (Nat.le_trans (Nat.sub_le n j) hn)
  have he : 2^n*2^n = 2^(2*n) := by rw [← Nat.pow_add, Nat.two_mul]
  rw [he] at hm
  have hp := Nat.two_pow_pos (2*n)
  rw [Nat.pow_succ]
  omega

/-- Concrete encoded operands witness the width hypothesis. Encoding and
multiplication are not included in this division receipt. -/
theorem encoded_binomial_division (n j : Nat) (hj : j < n) :
    let xs := encodeCoord (2*n+1) ((statsRun n j).1*(n-j))
    let den := List.replicate (j+1) ()
    decodeCoord (divideWord den xs).1 = (statsRun n (j+1)).1 ∧
      (divideWord den xs).2 = [] ∧
      (divide den xs).visits ≤ (2*n+1)*(2*n+1) := by
  dsimp only
  have hd := binomial_division n j (List.replicate (j+1) ())
    (encodeCoord (2*n+1) ((statsRun n j).1*(n-j))) (by simp)
    (decode_encodeCoord _ _ (binomial_numerator_lt n j))
  exact ⟨hd.1,hd.2,binomial_division_cost n j _ _ hj (by simp)
    (by rw [encodeCoord_length]; exact Nat.le_refl _)⟩

example : divideWord [(),(),()] [false,true,true] = ([false,true,false],[]) := by decide
example : divideWord [(),(),()] [true,true,true] = ([false,true,false],[()]) := by decide
example : divideWord [()] [true,false,true] = ([true,false,true],[]) := by decide
example : divideWord [(),()] [] = ([],[]) := by decide

#print axioms cancel_none
#print axioms cancel_some
#print axioms cancelVisits_le
#print axioms divide_projection
#print axioms divide_spec
#print axioms divide_value
#print axioms binomial_division
#print axioms binomial_division_cost
#print axioms binomial_numerator_lt
#print axioms encoded_binomial_division
end GIR.Complexity.SmallDivisor
