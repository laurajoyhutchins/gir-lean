import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! A missing arithmetic primitive for the actual signed polynomial
representation. Subtraction traverses paired little-endian bits once;
the final borrow identifies a negative result. The unsigned addition
and multiplication implementations remain the recovered OAI routines.
The local receipt counts digit transitions, not a compiled TM trace. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

def differenceBit (a b borrow : Bool) : Bool := (a.xor b).xor borrow

def nextBorrow (a b borrow : Bool) : Bool :=
  (!a && (b || borrow)) || (b && borrow)

theorem fullSubtractor_correct (a b borrow : Bool) :
    bitVal (differenceBit a b borrow) + bitVal b + bitVal borrow =
      bitVal a + 2*bitVal (nextBorrow a b borrow) := by
  cases a <;> cases b <;> cases borrow <;> decide

structure BorrowReceipt where
  word : List Bool
  borrow : Bool
  digits : Nat
  deriving DecidableEq, Repr

/-- Equal-width subtraction over already paired digits. All the recursive
calls act on strictly shorter actual lists. -/
def subtractPairs (borrow : Bool) : List (Bool × Bool) → BorrowReceipt
  | [] => ⟨[],borrow,0⟩
  | (a,b)::rest =>
    let out := subtractPairs (nextBorrow a b borrow) rest
    ⟨differenceBit a b borrow :: out.word, out.borrow, out.digits+1⟩

theorem subtractPairs_lengths (borrow : Bool) (ps : List (Bool × Bool)) :
    (subtractPairs borrow ps).word.length = ps.length ∧
      (subtractPairs borrow ps).digits = ps.length := by
  induction ps generalizing borrow with
  | nil => simp [subtractPairs]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have h := ih (nextBorrow a b borrow)
    simp [subtractPairs,h.1,h.2]

/-- Exact unsigned residue identity. This covers underflow without
silently replacing it by Nat subtraction or a default value. -/
theorem subtractPairs_correct (borrow : Bool) (ps : List (Bool × Bool)) :
    toNat (subtractPairs borrow ps).word + toNat (ps.map Prod.snd) + bitVal borrow =
      toNat (ps.map Prod.fst) + 2^ps.length*bitVal (subtractPairs borrow ps).borrow := by
  induction ps generalizing borrow with
  | nil => simp [subtractPairs]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    have h := ih (nextBorrow a b borrow)
    have hb := fullSubtractor_correct a b borrow
    simp only [subtractPairs,List.map_cons,List.length_cons,toNat_cons,Nat.pow_succ]
    have hm : 2^ps.length * 2 * bitVal (subtractPairs (nextBorrow a b borrow) ps).borrow =
        2*(2^ps.length * bitVal (subtractPairs (nextBorrow a b borrow) ps).borrow) := by ac_rfl
    rw [hm]
    omega

/-- Every unsigned word lies strictly below its binary modulus, including
the empty word, which represents zero. -/
theorem unsigned_word_lt (xs : List Bool) : toNat xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp [bitVal,Nat.pow_succ] at * <;> omega

theorem subtractPairs_borrow_iff (ps : List (Bool × Bool)) :
    (subtractPairs false ps).borrow = true ↔
      toNat (ps.map Prod.fst) < toNat (ps.map Prod.snd) := by
  have h := subtractPairs_correct false ps
  have ht := unsigned_word_lt (subtractPairs false ps).word
  rw [(subtractPairs_lengths false ps).1] at ht
  cases hb : (subtractPairs false ps).borrow <;>
    simp [hb,bitVal] at h ⊢ <;> omega

theorem subtractPairs_noBorrow (ps : List (Bool × Bool))
    (h : toNat (ps.map Prod.snd) ≤ toNat (ps.map Prod.fst)) :
    toNat (subtractPairs false ps).word =
      toNat (ps.map Prod.fst) - toNat (ps.map Prod.snd) := by
  have hb : (subtractPairs false ps).borrow = false := by
    cases he : (subtractPairs false ps).borrow
    · rfl
    · have hn := (subtractPairs_borrow_iff ps).mp he
      omega
  have he := subtractPairs_correct false ps
  simp [hb,bitVal] at he
  omega

/-- Sign-magnitude code; redundant zero signs are harmless semantically.
Canonicalization and arbitrary-width padding remain separate obligations. -/
structure SignedWord where
  negative : Bool
  magnitude : List Bool
  deriving DecidableEq, Repr

def SignedWord.value (x : SignedWord) : Int :=
  if x.negative then -(toNat x.magnitude : Int) else (toNat x.magnitude : Int)

/-- The sign rule plus the recovered unsigned multiplication receipt.
Only the unsigned primitive's event count is claimed here; the sign
operation needs a separate constant machine charge. -/
def signedMul (x y : SignedWord) : SignedWord × Nat :=
  let out := mulRun x.magnitude y.magnitude
  (⟨x.negative.xor y.negative,out.1⟩,out.2.length)

theorem signedMul_correct_and_cost (x y : SignedWord) :
    (signedMul x y).1.value = x.value*y.value ∧
      (signedMul x y).2 ≤
        40*(x.magnitude.length+1)*(x.magnitude.length+y.magnitude.length+1) := by
  have h := mulRun_correct_and_cost x.magnitude y.magnitude
  constructor
  · rcases x with ⟨sx,xs⟩
    rcases y with ⟨sy,ys⟩
    cases sx <;> cases sy <;>
      simp [signedMul,SignedWord.value,h.1] <;> ring
  · exact h.2

example : subtractPairs false [(false,true),(true,false)] = ⟨[true,false],false,2⟩ := by decide
example : subtractPairs false [(false,true)] = ⟨[true],true,1⟩ := by decide
example : (signedMul ⟨true,[true,true]⟩ ⟨false,[false,true]⟩).1.value = -6 := by decide

#print axioms fullSubtractor_correct
#print axioms subtractPairs_lengths
#print axioms subtractPairs_correct
#print axioms unsigned_word_lt
#print axioms subtractPairs_borrow_iff
#print axioms subtractPairs_noBorrow
#print axioms signedMul_correct_and_cost
end GIR.Complexity
