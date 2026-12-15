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

/-- Numerical dimensions at an arbitrary candidate scale. -/
abbrev rateAt (s : Nat) : Nat := s^5
abbrev widthAt (s : Nat) : Nat := universalK (4*rateAt s)

def scheduleRate (n : Nat) : Nat := rateAt (scheduleScale n)
def scheduleWidth (n : Nat) : Nat := widthAt (scheduleScale n)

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

/-- The address-local type cover reduces the highest padding term
from K^5 to K^4. The scheduled address cardinality K is at least two. -/
theorem schemeSlack_le_colorPower (g k : Nat) (hg : 2 ≤ g)
    (hK : 2 ≤ g^(2*k)) :
    schemeSlack g k ≤ 16*(g^(2*k))^4 := by
  let K := g^(2*k)
  change 2 ≤ K at hK
  have hp : 0 < K := by omega
  have h1 : K ≤ K^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have h2 : K^2 ≤ K^3 := Nat.pow_le_pow_right hp (by decide)
  have hL := databaseSizeRun_le_colorPower g k hg
  change databaseSizeRun k ≤ K at hL
  have hLK := Nat.mul_le_mul_left (K^2) hL
  rw [show K^2*K = K^3 by ring] at hLK
  have hpow : 2*K^3 ≤ K^4 := by
    rw [show K^4 = K*K^3 by ring]
    exact Nat.mul_le_mul_right _ hK
  have hsum : 4*K+3*K^2+6*K^3+K^2*databaseSizeRun k ≤ 7*K^4 := by
    omega
  change 3*K+3*K^2*(1+2*K+3*K^2)+K^2*databaseSizeRun k+K ≤ 16*K^4
  have he : 3*K+3*K^2*(1+2*K+3*K^2)+K^2*databaseSizeRun k+K =
      4*K+3*K^2+6*K^3+9*K^4+K^2*databaseSizeRun k := by ring
  rw [he]
  omega

/-- The executable universalK is bounded by a fixed cubic in q,
without depending on any implicit asymptotic constant. -/
theorem universalK_le_cubic (q : Nat) :
    universalK q ≤ 64*q^2*(q+1) := by
  have h := Nat.log2_le_self q
  calc
    universalK q ≤ q*(q*(32*(q.log2+1))) := universalK_le_limit q
    _ ≤ 64*q^2*(q.log2+1) := by
      rw [show q*(q*(32*(q.log2+1))) = 32*q^2*(q.log2+1) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ 64*q^2*(q+1) := Nat.mul_le_mul_left _ (by omega)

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
  have hk : 0 < k := scheduled_k_pos (scheduleRate n) (by omega)
  have hK : 2 ≤ g^(2*k) := by
    have hg' : 0 < g := by omega
    exact hg.trans (by simpa using Nat.pow_le_pow_right hg' (show 1 ≤ 2*k by omega))
  have hlog : g ≤ 2^(g.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega : g ≠ 0)).1 (Nat.lt_succ_self _))
  calc
    _ ≤ 16*(g^(2*k))^4 := schemeSlack_le_colorPower g k hg hK
    _ ≤ 2^4*((2^(g.log2+1))^(2*k))^4 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.pow_le_pow_left hlog _) _)
    _ = 2^(placementSlackExponent (scheduleScale n)) := by
      change 2^4*((2^(g.log2+1))^(2*k))^4 = 2^(4+8*k*(g.log2+1))
      have hexp : 4 + (g.log2+1)*(2*k*4) = 4+8*k*(g.log2+1) := by ring
      rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,hexp]

#print axioms schedule_parameters_valid
#print axioms databaseSizeRun_le_colorPower
#print axioms schemeSlack_le_colorPower
#print axioms universalK_le_cubic
#print axioms scheduleWidth_le
#print axioms scheduledSlack_le
end GIR.Complexity
