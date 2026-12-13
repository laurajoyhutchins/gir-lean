import GIR.Contract.Specification
import ToTuring.Lib.Nat1

/-! The frozen output convention equals the standard binary digit encoding.
The fuel in the specification is not a loop bound used by the machine. -/
namespace GIR.Complexity.ContractAnswer
open GIR.Contract.V1 Groundwork

private theorem bits_step (n : Nat) (hn : n ≠ 0) :
    Nat.bits n = (n % 2 == 1) :: Nat.bits (n / 2) := by
  have h : Nat.bit (n % 2 == 1) (n / 2) = n := by
    rw [Nat.bit_val]
    have hm : n % 2 < 2 := Nat.mod_lt _ (by decide)
    have hd := Nat.mod_add_div n 2
    by_cases he : n % 2 = 1
    · simp [he]; omega
    · have hz : n % 2 = 0 := by omega
      simp [hz]; omega
  conv_lhs => rw [← h]
  apply Nat.bits_append_bit
  intro hz
  by_contra hf
  apply hn
  rw [← h, hz]
  have hb : (n % 2 == 1) = false := by cases hb : (n % 2 == 1) <;> simp_all
  simp [hb, Nat.bit_val]

private theorem aux_bits (fuel n : Nat) (h : n ≤ fuel) : binaryAux fuel n = Nat.bits n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n; rfl
    · simp only [binaryAux, beq_iff_eq, ite_eq_right hn, signBit, bits_step n hn]
      congr 1
      exact ih _ (by have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1 < 2); omega)

def answer (n : Nat) : Word := if n = 0 then [false] else Nat.bits n

theorem answer_eq (n : Nat) : answer n = encodeAnswer n := by
  by_cases hn : n = 0
  · subst n; rfl
  · simp only [answer, encodeAnswer, beq_iff_eq, ite_eq_right hn]
    rw [aux_bits _ _ (by omega)]

theorem answer_poly : PolyT answer := by
  unfold answer
  fun_prop

#print axioms answer_eq
#print axioms answer_poly
end GIR.Complexity.ContractAnswer
