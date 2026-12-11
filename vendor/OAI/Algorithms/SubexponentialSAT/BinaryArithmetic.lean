import OAI.Algorithms.SubexponentialSAT.LeanCompat
import Mathlib.Tactic.Ring
namespace OAI.Algorithms
namespace SubexponentialSAT.BinaryArithmetic

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => bitVal b + 2 * toNat bs

@[simp] theorem bitVal_false : bitVal false = 0 := rfl
@[simp] theorem bitVal_true : bitVal true = 1 := rfl
@[simp] theorem toNat_nil : toNat [] = 0 := rfl
@[simp] theorem toNat_cons (b : Bool) (bs : List Bool) :
    toNat (b :: bs) = bitVal b + 2 * toNat bs := rfl

def sumBit (a b c : Bool) : Bool := (a.xor b).xor c
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem fullAdder_correct (a b c : Bool) :
    bitVal (sumBit a b c) + 2 * bitVal (carryBit a b c) =
      bitVal a + bitVal b + bitVal c := by
  cases a <;> cases b <;> cases c <;> decide

def carryAdd (c : Bool) : List Bool → List Bool
  | [] => if c then [true] else []
  | b :: bs => sumBit false b c :: carryAdd (carryBit false b c) bs

def addCarry (c : Bool) : List Bool → List Bool → List Bool
  | [], ys => carryAdd c ys
  | a :: xs, [] => sumBit a false c :: addCarry (carryBit a false c) xs []
  | a :: xs, b :: ys => sumBit a b c :: addCarry (carryBit a b c) xs ys

def add (xs ys : List Bool) : List Bool := addCarry false xs ys

theorem toNat_carryAdd (c : Bool) (ys : List Bool) :
    toNat (carryAdd c ys) = toNat ys + bitVal c := by
  induction ys generalizing c with
  | nil => cases c <;> simp [carryAdd, bitVal]
  | cons b bs ih =>
      simp only [carryAdd, toNat_cons, ih]
      have h := fullAdder_correct false b c
      simp only [bitVal_false, zero_add] at h
      omega

theorem toNat_addCarry (c : Bool) (xs ys : List Bool) :
    toNat (addCarry c xs ys) = toNat xs + toNat ys + bitVal c := by
  induction xs generalizing c ys with
  | nil => simp [addCarry, toNat_carryAdd]
  | cons a xs ih =>
      cases ys with
      | nil =>
          simp only [addCarry, toNat_cons, ih, toNat_nil]
          have h := fullAdder_correct a false c
          simp only [bitVal_false, add_zero] at h
          omega
      | cons b ys =>
          simp only [addCarry, toNat_cons, ih]
          have h := fullAdder_correct a b c
          omega

@[simp]
theorem toNat_add (xs ys : List Bool) :
    toNat (add xs ys) = toNat xs + toNat ys := by
  simp [add, toNat_addCarry]

theorem length_carryAdd (c : Bool) (ys : List Bool) :
    (carryAdd c ys).length ≤ ys.length + 1 := by
  induction ys generalizing c with
  | nil => cases c <;> simp [carryAdd]
  | cons b bs ih =>
      simp only [carryAdd, List.length_cons]
      have h := ih (carryBit false b c)
      omega

theorem length_addCarry (c : Bool) (xs ys : List Bool) :
    (addCarry c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil => simpa [addCarry] using length_carryAdd c ys
  | cons a xs ih =>
      cases ys with
      | nil =>
          simp only [addCarry, List.length_cons, List.length_nil, Nat.max_zero]
          have h := ih (carryBit a false c) []
          simp only [List.length_nil, Nat.max_zero] at h
          omega
      | cons b ys =>
          simp only [addCarry, List.length_cons]
          have h := ih (carryBit a b c) ys
          omega

theorem length_add (xs ys : List Bool) :
    (add xs ys).length ≤ max xs.length ys.length + 1 :=
  length_addCarry false xs ys

/-- Shift-and-add multiplication; no natural-number arithmetic is executed
by this data routine. Leading zero bits are allowed in its output. -/
def mul : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, ys =>
      let shifted := false :: mul bs ys
      if b then add ys shifted else shifted

@[simp]
theorem toNat_mul (xs ys : List Bool) :
    toNat (mul xs ys) = toNat xs * toNat ys := by
  induction xs with
  | nil => simp [mul]
  | cons b bs ih =>
      cases b <;> simp [mul, ih] <;> ring

/-- A deliberately loose output-width bound that needs no normalization. -/
theorem length_mul (xs ys : List Bool) :
    (mul xs ys).length ≤ 2 * xs.length + ys.length := by
  induction xs with
  | nil => simp [mul]
  | cons b bs ih =>
      cases b with
      | false => simp only [mul, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      | true =>
          simp only [mul, ↓reduceIte]
          have h := length_add ys (false :: mul bs ys)
          simp only [List.length_cons] at h ⊢
          omega

end SubexponentialSAT.BinaryArithmetic

end OAI.Algorithms
