import GIR.Geography.UnifiedScheme
import GIR.Complexity.Parameters.Scale
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Explicit, graph-independent resource envelopes for the coupled
parameter schedule. These estimates deliberately trade constants for
simple integer arithmetic. They do not yet assert a limit or a bound
on the cost of computing a prepared object. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

def scheduleRate (n : Nat) : Nat := (scheduleScale n)^5
def scheduleWidth (n : Nat) : Nat := universalK (4*scheduleRate n)

theorem scheduleRate_ge (n : Nat) : 3 ≤ scheduleRate n := by
  have h := Nat.pow_le_pow_left (scheduleScale_ge n) 5
  exact (by decide : 3 ≤ 3^5).trans h

theorem schedule_parameters_valid (n : Nat) :
    0 < (1 : Nat) ∧ 2*1 < scheduleRate n ∧ 2 ≤ scheduleRate n := by
  have h := scheduleRate_ge n
  omega

private theorem self_le_two_pow (j : Nat) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos j
    omega

theorem databaseSizeRun_le_colorPower (g k : Nat) (hg : 2 ≤ g) :
    databaseSizeRun k ≤ g^(2*k) := by
  exact ((statsRun_bounds (2*k) k).1).trans (Nat.pow_le_pow_left hg _)

/-- All three padding terms and the extra cluster slack fit below
a fixed fifth power of the color-address cardinality. -/
theorem schemeSlack_le_colorPower (g k : Nat) (hg : 2 ≤ g) :
    schemeSlack g k ≤ 17*(g^(2*k))^5 := by
  let K := g^(2*k)
  have hp : 0 < K := Nat.pow_pos (by omega)
  have h1 : K ≤ K^5 := by
    simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 5)
  have h2 : K^2 ≤ K^5 := Nat.pow_le_pow_right hp (by decide)
  have h3 : K^3 ≤ K^5 := Nat.pow_le_pow_right hp (by decide)
  have h4 : K^4 ≤ K^5 := Nat.pow_le_pow_right hp (by decide)
  have hL := databaseSizeRun_le_colorPower g k hg
  change databaseSizeRun k ≤ K at hL
  have hLK := Nat.mul_le_mul_left (K^2) hL
  have hprod : K^2*K = K^3 := by ring
  rw [hprod] at hLK
  change 3*K+3*K^2*(1+K+K^2+K^3)+K^2*databaseSizeRun k+K ≤ 17*K^5
  have he : 3*K+3*K^2*(1+K+K^2+K^3)+K^2*databaseSizeRun k+K =
      4*K+3*K^2+3*K^3+3*K^4+3*K^5+K^2*databaseSizeRun k := by ring
  rw [he]
  omega

/-- An explicit binary exponent bounds the padding/slack even with
growing g and k. The bound is intentionally weaker than using log2 g. -/
theorem schemeSlack_le_two_pow (g k : Nat) (hg : 2 ≤ g) :
    schemeSlack g k ≤ 2^(5+10*k*g) := by
  have hK : g^(2*k) ≤ (2^g)^(2*k) :=
    Nat.pow_le_pow_left (self_le_two_pow g) _
  have h := Nat.mul_le_mul
    (by decide : 17 ≤ 2^5) (Nat.pow_le_pow_left hK 5)
  calc
    _ ≤ 17*(g^(2*k))^5 := schemeSlack_le_colorPower g k hg
    _ ≤ 2^5*((2^g)^(2*k))^5 := h
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring

/-- The executable universalK is bounded by a fixed cubic in q,
without depending on any implicit asymptotic constant. -/
theorem universalK_le_cubic (q : Nat) :
    universalK q ≤ 64*q^2*(q+1) := by
  unfold universalK
  have h := Nat.log2_le_self q
  have he : q*(2*(q*(32*(q.log2+1)))) = 64*q^2*(q.log2+1) := by ring
  rw [he]
  exact Nat.mul_le_mul_left _ (by omega)

theorem scheduleWidth_le (n : Nat) :
    scheduleWidth n ≤ 5120*(scheduleScale n)^15 := by
  let s := scheduleScale n
  let r := scheduleRate n
  have hr : 1 ≤ r := by have h := scheduleRate_ge n; omega
  have hq : 4*r+1 ≤ 5*r := by omega
  calc
    _ ≤ 64*(4*r)^2*(4*r+1) := universalK_le_cubic _
    _ ≤ 64*(4*r)^2*(5*r) := Nat.mul_le_mul_left _ hq
    _ = _ := by
      change 64*(4*(s^5))^2*(5*(s^5)) = 5120*s^15
      ring

/-- The resource bound consumed by the schedule selector is the
same bound that is proved for the actual geographic placement. -/
theorem scheduledSlack_le (n : Nat) :
    schemeSlack (scheduleRate n) (scheduleWidth n) ≤
      2^(placementSlackExponent (scheduleScale n)) := by
  let g := scheduleRate n
  let k := scheduleWidth n
  have hg : 2 ≤ g := (schedule_parameters_valid n).2.2
  have hlog : g ≤ 2^(g.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega : g ≠ 0)).1 (Nat.lt_succ_self _))
  calc
    _ ≤ 17*(g^(2*k))^5 := schemeSlack_le_colorPower g k hg
    _ ≤ 2^5*((2^(g.log2+1))^(2*k))^5 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.pow_le_pow_left hlog _) _)
    _ = 2^(placementSlackExponent (scheduleScale n)) := by
      change 2^5*((2^(g.log2+1))^(2*k))^5 = 2^(5+10*k*(g.log2+1))
      rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
      congr 1
      ring

#print axioms schedule_parameters_valid
#print axioms databaseSizeRun_le_colorPower
#print axioms schemeSlack_le_colorPower
#print axioms schemeSlack_le_two_pow
#print axioms universalK_le_cubic
#print axioms scheduleWidth_le
#print axioms scheduledSlack_le
end GIR.Complexity
