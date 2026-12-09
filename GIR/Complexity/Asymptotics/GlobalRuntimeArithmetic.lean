import Lean
namespace GIR.Complexity.GlobalRuntimeArithmetic

/-- Every controller visit charges its own polynomial work, leaf time,
and cleanup proportional to live leaf workspace. No cost is multiplied
by an additional traversal or a materialized list of leaves. -/
theorem total_le (A f g setup finish visits controller leafTime workspace t : Nat)
    (hA : 1 ≤ A)
    (hsetup : setup + finish ≤ A * 2^g)
    (hvisits : visits ≤ A * 2^f)
    (hcontroller : controller ≤ A)
    (hleaf : leafTime ≤ A * 2^g)
    (hspace : workspace ≤ A * 2^g)
    (ht : t ≤ setup + visits * (controller + leafTime + 514*workspace) + finish) :
    t ≤ 517 * A^2 * 2^(f+g) := by
  have hg : A ≤ A * 2^g := by
    simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := g))
  have hvisit : controller + leafTime + 514*workspace ≤ 516*(A*2^g) := by omega
  have hprod := Nat.mul_le_mul hvisits hvisit
  have he : (A*2^f)*(516*(A*2^g)) = 516*A^2*2^(f+g) := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.pow_one]
    ac_rfl
  rw [he] at hprod
  have ha2 : A ≤ A^2 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul_left A hA
  have haexp : A^2 ≤ A^2*2^(f+g) := by
    simpa using Nat.mul_le_mul_left (A^2) (Nat.one_le_two_pow (n := f+g))
  have hexp : 2^g ≤ 2^(f+g) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hbase := Nat.mul_le_mul ha2 hexp
  rw [show 517*A^2*2^(f+g) = 516*A^2*2^(f+g) + A^2*2^(f+g) by
    rw [show (517:Nat)=516+1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]]
  omega

#print axioms total_le
end GIR.Complexity.GlobalRuntimeArithmetic
