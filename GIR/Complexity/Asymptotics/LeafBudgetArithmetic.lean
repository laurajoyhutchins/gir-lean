import Lean
namespace GIR.Complexity.LeafBudgetArithmetic

def reductionCost (L : Nat) : Nat := 3000*(L+1)^4+7*L+23

theorem reductionCost_mono {L B : Nat} (h : L ≤ B) :
    reductionCost L ≤ reductionCost B := by
  have hpow := Nat.mul_le_mul_left 3000
    (Nat.pow_le_pow_left (show L+1 ≤ B+1 by omega) 4)
  unfold reductionCost
  omega

theorem preparation_room {n L m B space : Nat}
    (hn : n ≤ B) (hL : L ≤ B) (hm : m ≤ B)
    (hs : B+reductionCost B ≤ space) :
    L+reductionCost L ≤ space ∧ reductionCost L ≤ reductionCost B ∧
      8*n+m+20 ≤ space := by
  have h := reductionCost_mono hL
  have hb : 8*B+B+20 ≤ B+reductionCost B := by
    have hp : B+1 ≤ (B+1)^4 := by
      rw [show (B+1)^4 = (B+1)^3*(B+1) from Nat.pow_succ _ _ , Nat.mul_comm]
      exact Nat.le_mul_of_pos_right (B+1) (Nat.pow_pos (by omega))
    unfold reductionCost
    omega
  omega

#print axioms reductionCost_mono
#print axioms preparation_room
end GIR.Complexity.LeafBudgetArithmetic
