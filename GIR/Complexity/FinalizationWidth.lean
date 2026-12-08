import GIR.Complexity.FinalizationBudget
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-! A mass envelope controls both canonical magnitude words. In particular,
using only the absolute difference of their values would be unsound. -/
namespace GIR.Complexity.FinalizationWidth
open OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

private theorem terminal_true_lower (lowBits : List Bool) :
    2 ^ lowBits.length ≤ toNat (lowBits ++ [true]) := by
  induction lowBits with
  | nil => decide
  | cons b xs ih =>
    simp only [List.length_cons, List.cons_append, toNat_cons, Nat.pow_succ]
    omega

/-- Uses the actual little-endian decoder. The zero convention is [false],
not an arbitrary zero-padded word. -/
theorem canonical_length (word : List Bool) (B : Nat)
    (hc : word = [false] ∨ ∃ lowBits : List Bool, word = lowBits ++ [true])
    (hv : toNat word ≤ 2^B) : word.length ≤ B+1 := by
  rcases hc with rfl | ⟨lowBits, rfl⟩
  · simp
  · have h := Nat.le_trans (terminal_true_lower lowBits) hv
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

/-- Bound both words independently using the absolute mass of the actual
positive and negative buckets. Cancellation does not reduce this budget. -/
theorem bucket_width (p q : List Bool) (B : Nat)
    (hp : p = [false] ∨ ∃ xs : List Bool, p = xs ++ [true])
    (hq : q = [false] ∨ ∃ xs : List Bool, q = xs ++ [true])
    (hm : toNat p + toNat q ≤ 2^B) :
    p.length + q.length ≤ 2*(B+1) := by
  have h₁ := canonical_length p B hp (by omega)
  have h₂ := canonical_length q B hq (by omega)
  omega

/-- Compose the checked numeric finalization allowance with the physical
bucket-mass envelope; T is an actual trace length only once a separate
machine theorem supplies its premise. -/
theorem finalization_time (p q : List Bool) (B n T : Nat)
    (hp : p = [false] ∨ ∃ xs : List Bool, p = xs ++ [true])
    (hq : q = [false] ∨ ∃ xs : List Bool, q = xs ++ [true])
    (hm : toNat p + toNat q ≤ 2^B)
    (ht : T ≤ 117*(p.length+q.length)+6*n+144) :
    T ≤ 234*B+6*n+378 := by
  have h := bucket_width p q B hp hq hm
  omega

/-- If the bucket difference is zero, both words may nevertheless be wide. -/
example : let w := List.replicate 20 false ++ [true]
    toNat w - toNat w = 0 ∧ w.length+w.length = 42 := by decide
example : ([false] : List Bool).length + [false].length ≤ 2*(0+1) := by decide
example : toNat [false,false,true] + toNat [true,false,true] = 9 := by decide

#print axioms canonical_length
#print axioms bucket_width
#print axioms finalization_time
end GIR.Complexity.FinalizationWidth
