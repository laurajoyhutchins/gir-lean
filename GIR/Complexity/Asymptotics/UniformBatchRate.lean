import GIR.Complexity.Representation.ScheduledBatchVolume
import GIR.Complexity.Parameters.ScheduledBudgets
import GIR.Complexity.Parameters.UniformParameters
import GIR.Complexity.Asymptotics.UniformGrowth

/-! Actual batch enumeration under the coupled schedule. Only the
combinatorial multiplicity is bounded here; this is not a bit-time bound
on producing the coefficients. The ambient n selects the rate once,
while the reduced graph size N may vary across DFS terminals. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open ScheduledBatchVolume

private theorem maskLeafCount_zero_cap (E : Nat) : maskLeafCount E 0 = 1 := by
  induction E with
  | zero => rfl
  | succ E ih => simp [maskLeafCount, ih]

/-- Round the existing analytic estimate upward once, after multiplying
the incidence bound by the binary logarithmic factor. -/
theorem maskLeafCount_integer_rate (E D r L : Nat)
    (hE : E ≤ D) (hr : 0 < r) (hbase : 4*r ≤ 2^L) :
    maskLeafCount E (D/r) ≤ (D/r+1)*2^(D*L/r+1) := by
  by_cases hD : D = 0
  · have hz : E = 0 := by omega
    subst D
    subst E
    simp [maskLeafCount]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hbase' : 4*(r : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hbase
  have hq : 0 ≤ (D : ℝ)/(r : ℝ) := by positivity
  have hround : D*L ≤ (D*L/r+1)*r := by
    have hm := Nat.mod_lt (D*L) hr
    have he := Nat.mod_add_div (D*L) r
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (D*L/r) r]
    omega
  have hround' : (D : ℝ)*(L : ℝ) ≤ ((D*L/r+1 : Nat) : ℝ)*(r : ℝ) := by
    exact_mod_cast hround
  have hx : (L : ℝ)*((D : ℝ)/(r : ℝ)) ≤ ((D*L/r+1 : Nat) : ℝ) := by
    calc
      _ = ((D : ℝ)*(L : ℝ))/(r : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hr').2 hround'
  have hp : (4*(r : ℝ))^((D : ℝ)/(r : ℝ)) ≤ (2 : ℝ)^(D*L/r+1 : Nat) := by
    calc
      _ ≤ ((2 : ℝ)^L)^((D : ℝ)/(r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase' hq
      _ = (2 : ℝ)^((L : ℝ)*((D : ℝ)/(r : ℝ))) := by
        rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),Real.rpow_natCast]
      _ ≤ (2 : ℝ)^((D*L/r+1 : Nat) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
      _ = _ := Real.rpow_natCast _ _
  have h := maskLeafCount_padded_rate E D r hE (Nat.pos_of_ne_zero hD) hr
  have h' := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact_mod_cast h'

def batchRateExponent (N r L : Nat) : Nat := 2*(N/r)+3*N*L/r+1

/-- Both branches of scheduledPrepared, including cap zero in the direct
branch. The physical axis factor and the mask polynomial prefactor
remain explicit. -/
theorem scheduled_batch_integer_rate (N r L : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hbase : 4*r ≤ 2^L)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    batchCount 1 r r N f ≤
      (3*N/r+1)*(2*universalK (4*r))*2^(batchRateExponent N r L) := by
  let s := preparedView (scheduledPrepared 1 r r N f)
  have h := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hD : domainCard s.domains ≤ 2^(N/r) := by
    simpa [s] using scheduled_domainCard_le 1 r r N f (by decide) (by omega) (by omega) hv
  have hE : s.incidences.length ≤ 3*N := scheduled_incidenceCount_le 1 r r N f hv
  have hw : s.width = 2*universalK (4*r) := by
    change 2*(scheduledPrepared 1 r r N f).placement.k = _
    rw [h.dimensions.2]
  have hmask : maskLeafCount s.incidences.length (scheduledCap 1 r r N) ≤
      (3*N/r+1)*2^(3*N*L/r+1) := by
    unfold scheduledCap
    split
    · rw [maskLeafCount_zero_cap]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    · simpa only [Nat.mul_one] using
        maskLeafCount_integer_rate s.incidences.length (3*N) r L hE (by omega) hbase
  change domainCard s.domains^2 * maskLeafCount s.incidences.length (scheduledCap 1 r r N) *
      s.width ≤ _
  rw [hw]
  calc
    _ ≤ (2^(N/r))^2 * ((3*N/r+1)*2^(3*N*L/r+1)) * (2*universalK (4*r)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hmask)
    _ = _ := by
      unfold batchRateExponent
      rw [show 2*(N/r)+3*N*L/r+1 = (N/r)*2+(3*N*L/r+1) by omega,
        show (2 : Nat)^((N/r)*2+(3*N*L/r+1)) = (2^(N/r))^2 * 2^(3*N*L/r+1) by rw [Nat.pow_add, Nat.pow_mul]]
      ac_rfl

/-- The base 4r is bounded using the same scale as the rate r=s^5.
This does not introduce a factor log N in the mask exponent. -/
def scheduleLogFactor (n : Nat) : Nat := 5*((scheduleScale n).log2+1)+2

theorem schedule_mask_base_le (n : Nat) :
    4*scheduleRate n ≤ 2^(scheduleLogFactor n) := by
  have h := le_two_pow_upperExponent (scheduleScale n)
  unfold upperExponent at h
  unfold scheduleRate scheduleLogFactor
  calc
    _ ≤ 4*(2^((scheduleScale n).log2+1))^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by
      rw [← Nat.pow_mul, Nat.pow_add, Nat.mul_comm 5 ((scheduleScale n).log2+1)]
      norm_num <;> ac_rfl

/-- Uniform domination for every terminal size within a fixed density
envelope. C is fixed independently of the rate and input. -/
theorem batchRateExponent_uniform_le (n N C : Nat)
    (hN : N ≤ C*(scheduleScale n)^4*n) :
    batchRateExponent N (scheduleRate n) (scheduleLogFactor n) ≤
      n*((23*C)*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1 := by
  let s := scheduleScale n
  let r := scheduleRate n
  let L := scheduleLogFactor n
  have hr : 0 < r := by have h := scheduleRate_ge n; omega
  have hL : 2+3*L ≤ 23*(s.log2+1) := by
    unfold L scheduleLogFactor s
    omega
  have h1 := Nat.div_mul_le_self N r
  have h2 := Nat.div_mul_le_self (3*N*L) r
  have hsum : (2*(N/r)+3*N*L/r)*r ≤ N*(2+3*L) := by
    calc
      _ = 2*((N/r)*r)+(3*N*L/r)*r := by ring
      _ ≤ 2*N+3*N*L := Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
      _ = _ := by ring
  have hbound : N*(2+3*L) ≤ n*((23*C)*s^4*(s.log2+1)) := by
    calc
      _ ≤ (C*s^4*n)*(23*(s.log2+1)) := Nat.mul_le_mul hN hL
      _ = _ := by ring
  have hdiv := (Nat.le_div_iff_mul_le hr).2 (hsum.trans hbound)
  change 2*(N/r)+3*N*L/r+1 ≤ n*((23*C)*s^4*(s.log2+1))/r+1
  exact Nat.add_le_add_right hdiv 1

/-- One explicit exponent function dominates all admitted terminal batch
rates with a common fixed density multiplier, and is sublinear in the
original ambient variable count. Polynomial prefactors and support and
arithmetic costs are separate. -/
theorem uniform_batch_rate (C : Nat) :
    ∃ F : Nat → Nat, SublinearExponent F ∧
      ∀ n N, N ≤ C*(scheduleScale n)^4*n →
      ∀ f : GIR.CNF.Formula, validGraph N (f.map (List.map Prod.fst)) = true →
        batchCount 1 (scheduleRate n) (scheduleRate n) N f ≤
          (3*N/scheduleRate n+1)*(2*scheduleWidth n)*2^(F n) := by
  refine ⟨fun n => n*((23*C)*(scheduleScale n)^4*((scheduleScale n).log2+1))/
    (scheduleScale n)^5+1,scheduled_principal_sublinear (23*C),?_⟩
  intro n N hN f hv
  exact (scheduled_batch_integer_rate N (scheduleRate n) (scheduleLogFactor n) f
    (scheduleRate_ge n) (schedule_mask_base_le n) hv).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (batchRateExponent_uniform_le n N C hN)))

#print axioms maskLeafCount_integer_rate
#print axioms scheduled_batch_integer_rate
#print axioms schedule_mask_base_le
#print axioms batchRateExponent_uniform_le
#print axioms uniform_batch_rate
end GIR.Complexity
