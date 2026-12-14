import Lean

/-! The single executable scale used by the uniform parameter schedule and asymptotic bounds. -/
namespace GIR.Complexity

/-- The dyadic root uses only logarithms, division by a fixed constant
and binary exponentiation. Degree 21 leaves one power of slack over the
degree-20 placement envelope. Retain the old scale as a floor. -/
def scheduleScale (n : Nat) : Nat :=
  max (max 3 ((n+2).log2.log2)) (2^(((n+2).log2.log2)/21))

theorem scheduleScale_ge (n : Nat) : 3 ≤ scheduleScale n :=
  (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)

theorem scheduleScale_ge_loglog (n : Nat) : (n+2).log2.log2 ≤ scheduleScale n :=
  (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)

theorem scheduleScale_le_log (n : Nat) : scheduleScale n ≤ max 3 (n+2).log2 := by
  let L := (n+2).log2
  have hL : L ≠ 0 := by
    have h := (Nat.le_log2 (by omega : n+2 ≠ 0)).2 (show 2^1 ≤ n+2 by omega)
    change 1 ≤ L at h
    omega
  have hpow : 2^(L.log2/21) ≤ L :=
    (Nat.pow_le_pow_of_le (a:=2) (by decide) (Nat.div_le_self _ _)).trans
      (Nat.log2_self_le hL)
  exact Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.le_max_left _ _,
    (Nat.log2_le_self L).trans (Nat.le_max_right _ _)⟩,
    hpow.trans (Nat.le_max_right _ _)⟩

/-- The lower bound on the dyadic root also expresses its growth rate
without evaluating a huge input or using real powers. -/
theorem scheduleScale_dyadic_lower (n : Nat) :
    2^(((n+2).log2.log2)/21) ≤ scheduleScale n :=
  Nat.le_max_right _ _

theorem scheduleScale_dyadic_power_le_log (n : Nat) :
    (2^(((n+2).log2.log2)/21))^21 ≤ (n+2).log2 := by
  let L := (n+2).log2
  have hL : L ≠ 0 := by
    have h := (Nat.le_log2 (by omega : n+2 ≠ 0)).2 (show 2^1 ≤ n+2 by omega)
    change 1 ≤ L at h
    omega
  change (2^(L.log2/21))^21 ≤ L
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_of_le (a:=2) (by decide) (Nat.div_mul_le_self _ _)).trans
    (Nat.log2_self_le hL)

/-- The selected scale is at least half the real 21st root of log₂(n+2),
expressed entirely as a natural-number inequality. -/
theorem scheduleScale_log_lt_scaled_power (n : Nat) :
    (n+2).log2 < (2*scheduleScale n)^21 := by
  let L := (n+2).log2
  have hL : L ≠ 0 := by
    have h := (Nat.le_log2 (by omega : n+2 ≠ 0)).2 (show 2^1 ≤ n+2 by omega)
    change 1 ≤ L at h
    omega
  have hlog : L < 2^(L.log2+1) :=
    (Nat.log2_lt hL).1 (Nat.lt_succ_self _)
  have hdiv : L.log2+1 ≤ (L.log2/21+1)*21 := by omega
  have hroot : 2^(L.log2/21) ≤ scheduleScale n := scheduleScale_dyadic_lower n
  calc
    L < 2^(L.log2+1) := hlog
    _ ≤ 2^((L.log2/21+1)*21) := Nat.pow_le_pow_of_le (a:=2) (by decide) hdiv
    _ = (2*2^(L.log2/21))^21 := by rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2]
    _ ≤ (2*scheduleScale n)^21 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hroot) _

#print axioms scheduleScale_log_lt_scaled_power
#print axioms scheduleScale_ge
#print axioms scheduleScale_ge_loglog
#print axioms scheduleScale_le_log
#print axioms scheduleScale_dyadic_lower
#print axioms scheduleScale_dyadic_power_le_log

end GIR.Complexity
