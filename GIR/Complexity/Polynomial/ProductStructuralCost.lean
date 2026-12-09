import GIR.Complexity.Polynomial.PolynomialOperations
import GIR.Complexity.Polynomial.PolynomialSupportBounds
import GIR.Algebra.PolynomialSupport
import Lean.Elab.Tactic.Omega

/-! Compose the actual metered multiplication over the entire factor list.
The running degree bound reserves the degree of every unprocessed factor.
Every intermediate polynomial has unique physical keys. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Scheme

def physicalProductReceipt (u : Nat) (ps : List Poly) : Poly × Nat :=
  foldReceipt mulReceipt (scalar u 1) ps

theorem physicalProductReceipt_value (u : Nat) (ps : List Poly) :
    (physicalProductReceipt u ps).1 = product u ps := by
  exact foldReceipt_value mulReceipt mul mulReceipt_value _ _

/-- A fixed global universe bounds all intermediate multiplication
receipts, while the degree invariant advances one factor at a time. -/
theorem physicalProductFold_cost (u D A G : Nat) (ps : List Poly) (acc : Poly)
    (ha : KeysWithin (BoundedKey u A) acc)
    (hn : (keys acc).Nodup)
    (hp : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p ∧ (keys p).Nodup)
    (hG : A+ps.length*D ≤ G) :
    (foldReceipt mulReceipt acc ps).2 ≤
      ((((G+1)^u+2)*(G+1)^u+1)*(G+1)^u+1)*ps.length := by
  induction ps generalizing A acc with
  | nil => simp [foldReceipt]
  | cons p ps ih =>
    let K := (G+1)^u
    let B := ((K+2)*K+1)*K
    have hpp := hp p (by simp)
    have hAD : A+D ≤ G := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hG
      omega
    have hA : A ≤ G := by omega
    have hD : D ≤ G := by omega
    have hk (j : Nat) (hj : j ≤ G) : (j+1)^u ≤ K :=
      Nat.pow_le_pow_left (by omega) _
    have hacc := (bounded_support_length_le _ _ _ hn ha).trans (hk A hA)
    have hplen := (bounded_support_length_le _ _ _ hpp.2 hpp.1).trans (hk D hD)
    have hm := mulReceipt_bounded_cost u A D acc p ha hpp.1
    have hcost : (mulReceipt acc p).2 ≤ B := by
      apply hm.trans
      exact Nat.mul_le_mul
        (Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.add_le_add_right (hk (A+D) hAD) 2) hplen) 1) hacc
    have hnext : KeysWithin (BoundedKey u (A+D)) (mulReceipt acc p).1 := by
      rw [mulReceipt_value]
      exact keysWithin_mul_bounded u A D acc p ha hpp.1
    have hnextN : (keys (mulReceipt acc p).1).Nodup := by
      rw [mulReceipt_value]
      exact keys_mul_nodup _ _
    have hg' : A+D+ps.length*D ≤ G := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hG
      omega
    have ht := ih (A+D) (mulReceipt acc p).1 hnext hnextN
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hg'
    change (foldReceipt mulReceipt (mulReceipt acc p).1 ps).2 ≤ (B+1)*ps.length at ht
    change (mulReceipt acc p).2+1+(foldReceipt mulReceipt (mulReceipt acc p).1 ps).2 ≤
      (B+1)*(ps.length+1)
    rw [Nat.mul_succ]
    omega

theorem physicalProductReceipt_cost (u D : Nat) (ps : List Poly)
    (hp : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p ∧ (keys p).Nodup) :
    let K := (ps.length*D+1)^u
    (physicalProductReceipt u ps).2 ≤ (((K+2)*K+1)*K+1)*ps.length := by
  exact physicalProductFold_cost u D 0 (ps.length*D) ps (scalar u 1)
    (scalar_support u 0 1) (scalar_keys_nodup u 1) hp (by simp)

#print axioms physicalProductReceipt_value
#print axioms physicalProductFold_cost
#print axioms physicalProductReceipt_cost
end GIR.Complexity
