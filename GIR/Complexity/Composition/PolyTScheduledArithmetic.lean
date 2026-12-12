import GIR.Complexity.Parameters.UniformParameters
import GIR.Complexity.Asymptotics.UniformGrowth
import GIR.Algebra.OwnershipQuotient

namespace GIR.Complexity.PolyTDenseTraversal
open GIR.Algebra.OwnershipQuotient
set_option maxHeartbeats 500000
/-- Exponent allowances are in the original ambient n, never the
possibly larger reduced terminal size N. -/
def principal (C n : Nat) : Nat :=
  n*((23*C)*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1

def supportExponent (C n : Nat) : Nat :=
  ((3*C+10)*10241)*(scheduleScale n)^16*((n+2).log2+1)

def structuralExponent (C n : Nat) : Nat :=
  principal C n + 2^(5+51200*(scheduleScale n)^20) + supportExponent C n

theorem structuralExponent_sublinear (C : Nat) : SublinearExponent (structuralExponent C) :=
  sublinearExponent_add
    (sublinearExponent_add (scheduled_principal_sublinear (23*C)) scheduled_slack_envelope_sublinear)
    (logarithmic_support_sublinear _ 16)

theorem principal_pos (C n : Nat) : 0 < principal C n := by unfold principal; exact Nat.succ_pos _

def logFactor (n : Nat) := 5*((scheduleScale n).log2+1)+2

theorem logFactor_base (n : Nat) : 4*scheduleRate n ≤ 2^(logFactor n) := by
  let s := scheduleScale n
  have hs : s ≤ 2^(s.log2+1) := Nat.le_of_lt ((Nat.log2_lt (by have := scheduleScale_ge n; exact Nat.ne_of_gt (by omega : 0 < scheduleScale n))).1 (Nat.lt_succ_self s.log2))
  change 4*s^5 ≤ 2^(5*(s.log2+1)+2)
  calc
    _ ≤ 4*(2^(s.log2+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = _ := by rw [← Nat.pow_mul, Nat.pow_add, Nat.mul_comm (s.log2+1) 5]; rw [Nat.mul_comm]

theorem principal_bounds (C n N : Nat) (hN : N ≤ C*(scheduleScale n)^4*n) :
    N/scheduleRate n ≤ principal C n ∧
    3*N*logFactor n/scheduleRate n+1 ≤ principal C n := by
  let s := scheduleScale n
  let r := scheduleRate n
  let L := logFactor n
  have hL : 3*L ≤ 23*(s.log2+1) := by unfold L logFactor s; omega
  have h1 : 1 ≤ 23*(s.log2+1) := by omega
  have hmul : 3*N*L ≤ n*((23*C)*s^4*(s.log2+1)) := by
    calc
      3*N*L = N*(3*L) := by ac_rfl
      _ ≤ (C*s^4*n)*(23*(s.log2+1)) := Nat.mul_le_mul hN hL
      _ = _ := by ring
  have hmul' : N ≤ n*((23*C)*s^4*(s.log2+1)) := by
    calc
      N ≤ C*s^4*n := hN
      _ ≤ (C*s^4*n)*(23*(s.log2+1)) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  exact ⟨(Nat.div_le_div_right hmul').trans (Nat.le_add_right _ _), Nat.add_le_add_right (Nat.div_le_div_right hmul) 1⟩

/-- The table domain is bounded using the actual cap and axis. A binary
encoding of the cap is not used as a surrogate for the allocation. -/
theorem support_bounds (C n N : Nat) (hN : N ≤ C*(scheduleScale n)^4*n) :
    let H := supportExponent C n
    3*N+2 ≤ 2^H ∧ 2*scheduleWidth n ≤ 2^H ∧ scheduleRate n ≤ 2^H ∧
    ∀ c ≤ 3*N, ∀ i < 2*scheduleWidth n, cells c i ≤ 2^H := by
  let s := scheduleScale n
  let L := (n+2).log2+1
  let Q := 3*C+2+4*s+L
  let W := 10240*s^15
  let H := supportExponent C n
  have hs : 1 ≤ s := (by decide : 1 ≤ 3).trans (scheduleScale_ge n)
  have hL : 1 ≤ L := by unfold L; omega
  have hw : 2*scheduleWidth n ≤ W := by
    have h := Nat.mul_le_mul_left 2 (scheduleWidth_le n)
    change 2*scheduleWidth n ≤ 10240*s^15
    rw [← show 2*(5120*s^15) = 10240*s^15 by ring]
    exact h
  have hC : 3*C+2 ≤ 2^(3*C+2) := Nat.le_of_lt Nat.lt_two_pow_self
  have hS : s^4 ≤ 2^(4*s) := by
    calc
      s^4 ≤ (2^s)^4 := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm]
  have hn : n+2 ≤ 2^L := Nat.le_of_lt ((Nat.log2_lt (by omega : n+2 ≠ 0)).1 (Nat.lt_succ_self (n+2).log2))
  have hN' : 3*N+2 ≤ (3*C+2)*s^4*(n+2) := by
    change N ≤ C*s^4*n at hN
    have h₁ := Nat.mul_le_mul_left 3 hN
    have h₂ : 1 ≤ s^4 := Nat.one_le_pow _ _ (by omega)
    have h₃ : 2 ≤ 2*s^4*(n+2) := by
      calc
        2 = 2*1*1 := by decide
        _ ≤ 2*s^4*(n+2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) (by omega)
    calc
      _ ≤ 3*(C*s^4*n)+2*s^4*(n+2) := Nat.add_le_add h₁ h₃
      _ ≤ 3*(C*s^4*(n+2))+2*s^4*(n+2) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by ring
  have hQ : 3*N+2 ≤ 2^Q := by
    calc
      _ ≤ (3*C+2)*s^4*(n+2) := hN'
      _ ≤ 2^(3*C+2)*2^(4*s)*2^L := Nat.mul_le_mul (Nat.mul_le_mul hC hS) hn
      _ = _ := by change 2^(3*C+2)*2^(4*s)*2^L = 2^((3*C+2+4*s)+L); rw [← Nat.pow_add, ← Nat.pow_add]
  have hSL : 1 ≤ s*L := Nat.mul_pos (by omega) (by omega)
  have hQ' : Q ≤ (3*C+10)*(s*L) := by
    have h1 : 3*C+2 ≤ (3*C+2)*(s*L) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h2 : 4*s ≤ 4*(s*L) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right s (by omega))
    have h3 : L ≤ s*L := Nat.le_mul_of_pos_left L (by omega)
    calc
      Q = (3*C+2+4*s)+L := rfl
      _ ≤ ((3*C+2)*(s*L)+4*(s*L))+(s*L) := Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = (3*C+7)*(s*L) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hWp : W+1 ≤ 10241*s^15 := by
    have h := Nat.one_le_pow 15 s (by omega : 0 < s)
    unfold W
    omega
  have hQW : Q*(W+1) ≤ H := by
    calc
      _ ≤ ((3*C+10)*(s*L))*(10241*s^15) := Nat.mul_le_mul hQ' hWp
      _ = _ := by unfold H supportExponent s L; ring
  have hQH : Q ≤ H := (Nat.le_mul_of_pos_right _ (by omega : 0 < W+1)).trans hQW
  have hW : W ≤ H := by
    have hQpos : 0 < Q := by unfold Q; omega
    exact (Nat.le_succ W).trans ((Nat.le_mul_of_pos_left _ hQpos).trans hQW)
  have hr : scheduleRate n ≤ W := by
    change s^5 ≤ 10240*s^15
    exact (Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 5 ≤ 15)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hWH : W ≤ 2^H := (Nat.le_of_lt Nat.lt_two_pow_self : W ≤ 2^W).trans (Nat.pow_le_pow_right (by decide) hW)
  refine ⟨hQ.trans (Nat.pow_le_pow_right (by decide) hQH),hw.trans hWH,hr.trans hWH,?_⟩
  intro c hc i hi
  rw [cells_formula]
  calc
    _ ≤ (3*N+2)*(3*N+2)^i := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (3*N+2)^(i+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ (2^Q)^(i+1) := Nat.pow_le_pow_left hQ _
    _ = 2^(Q*(i+1)) := by rw [Nat.pow_mul]
    _ ≤ 2^H := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (by omega : i+1 ≤ W+1)).trans hQW)


#print axioms structuralExponent_sublinear
#print axioms principal_bounds
#print axioms support_bounds
end GIR.Complexity.PolyTDenseTraversal
