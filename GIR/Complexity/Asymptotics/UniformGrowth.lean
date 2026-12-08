import Lean

namespace GIR.Complexity

/-- Integer formulation of `f(n) = o(n)` for nonnegative exponents.
The threshold may depend on the reciprocal accuracy, not on the input. -/
def SublinearExponent (f : Nat → Nat) : Prop :=
  ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N, q * f n ≤ n

/-- A fixed polynomial is eventually below the binary exponential.
A block argument avoids any imported real-analysis limits. -/
theorem polynomial_le_two_pow_eventually (C d : Nat) :
    ∃ S : Nat, ∀ s ≥ S, C * s^d ≤ 2^s := by
  let b := d+1
  let A := C * (2*b)^d
  refine ⟨b*(A+1), ?_⟩
  intro s hs
  let t := s / b
  have hb : 0 < b := by dsimp [b]; omega
  have ht : A+1 ≤ t := (Nat.le_div_iff_mul_le hb).2 (by simpa [Nat.mul_comm] using hs)
  have hbt : b*t ≤ s := by simpa [t, Nat.mul_comm] using Nat.div_mul_le_self s b
  have hrem := Nat.mod_lt s hb
  have hdecomp := Nat.mod_add_div s b
  have hst : s ≤ (2*b)*t := by
    have h1 : b ≤ b*t := by
      simpa using Nat.mul_le_mul_left b (show 1 ≤ t by omega)
    have h2 : (2*b)*t = b*t+b*t := by simp [Nat.add_mul, Nat.two_mul]
    rw [h2]
    change s % b < b at hrem
    change s % b + b*t = s at hdecomp
    omega
  have hpow : s^d ≤ ((2*b)*t)^d := Nat.pow_le_pow_left hst d
  calc
    C*s^d ≤ C*((2*b)*t)^d := Nat.mul_le_mul_left C hpow
    _ = A*t^d := by simp [A, Nat.mul_pow, Nat.mul_assoc]
    _ ≤ t*t^d := Nat.mul_le_mul_right _ (by omega)
    _ = t^b := by simp [b, Nat.pow_succ, Nat.mul_comm]
    _ ≤ (2^t)^b := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) b
    _ = 2^(b*t) := by rw [← Nat.pow_mul, Nat.mul_comm t b]
    _ ≤ 2^s := Nat.pow_le_pow_of_le (by decide) hbt

/-- Same executable expression as `scheduleScale` in UniformParameters.
Kept as a core-only function so this growth proof has no geography imports. -/
def growthScale (n : Nat) : Nat := max 3 ((n+2).log2.log2)

theorem growthScale_eventually_ge (S : Nat) :
    ∀ n ≥ 2^(2^(max 3 S)), max 3 S ≤ (n+2).log2.log2 := by
  intro n hn
  have h1 : 2^(max 3 S) ≤ (n+2).log2 :=
    (Nat.le_log2 (by omega)).2 (by omega)
  have hp : 0 < 2^(max 3 S) := Nat.two_pow_pos _
  exact (Nat.le_log2 (by omega)).2 h1

/-- Every exponential in a fixed polynomial of the double-logarithmic
scale is sublinear in the original variable count. All constants fixed. -/
theorem exponential_scale_sublinear (C d D : Nat) :
    SublinearExponent (fun n => 2^(C*(growthScale n)^d+D)) := by
  intro q
  obtain ⟨S,hS⟩ := polynomial_le_two_pow_eventually (C+D+q+1) d
  refine ⟨2^(2^(max 3 S)), ?_⟩
  intro n hn
  have hscale := growthScale_eventually_ge S n hn
  have hs : S ≤ growthScale n := by
    exact Nat.le_trans (Nat.le_max_right 3 S) (Nat.le_trans hscale (Nat.le_max_right _ _))
  have h3 : 3 ≤ (n+2).log2.log2 := Nat.le_trans (Nat.le_max_left 3 S) hscale
  have he : growthScale n = (n+2).log2.log2 := Nat.max_eq_right h3
  have hlog : 2^(growthScale n) ≤ (n+2).log2 := by
    rw [he]
    have hpos := Nat.two_pow_pos (max 3 S)
    have h1 : 2^(max 3 S) ≤ (n+2).log2 := (Nat.le_log2 (by omega)).2 (by omega)
    exact Nat.log2_self_le (by omega)
  have hpow : 1 ≤ (growthScale n)^d := Nat.one_le_pow _ _ (by unfold growthScale; omega)
  have hpoly : C*(growthScale n)^d+D+q+1 ≤ 2^(growthScale n) := by
    apply Nat.le_trans _ (hS _ hs)
    have hmul := Nat.mul_le_mul_left (D+q+1) hpow
    simp only [Nat.add_mul, Nat.one_mul] at hmul ⊢
    omega
  have hexp : 2^(C*(growthScale n)^d+D+q+1) ≤ n+2 :=
    Nat.le_trans (Nat.pow_le_pow_of_le (a:=2) (by decide) (Nat.le_trans hpoly hlog)) (Nat.log2_self_le (by omega))
  have hq : q ≤ 2^q := Nat.le_of_lt Nat.lt_two_pow_self
  have hmul := Nat.mul_le_mul_right (2^(C*(growthScale n)^d+D)) hq
  rw [← Nat.pow_add] at hmul
  rw [Nat.pow_succ, show C*(growthScale n)^d+D+q = q+(C*(growthScale n)^d+D) by omega] at hexp
  have hlarge : 2 ≤ n := by
    have h1 : 1 ≤ 2^(max 3 S) := Nat.one_le_two_pow
    exact Nat.le_trans (Nat.pow_le_pow_of_le (a:=2) (by decide) h1) hn
  dsimp
  omega

theorem sublinearExponent_mono {f g : Nat → Nat} (h : ∀ n, f n ≤ g n)
    (hg : SublinearExponent g) : SublinearExponent f := by
  intro q
  obtain ⟨N,hN⟩ := hg q
  exact ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left q (h n)) (hN n hn)⟩

theorem sublinearExponent_add {f g : Nat → Nat} (hf : SublinearExponent f)
    (hg : SublinearExponent g) : SublinearExponent (fun n => f n+g n) := by
  intro q
  obtain ⟨N,hN⟩ := hf (2*q)
  obtain ⟨M,hM⟩ := hg (2*q)
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  simp only [Nat.two_mul, Nat.add_mul] at h1 h2
  simp only [Nat.mul_add]
  omega

theorem scheduled_slack_envelope_sublinear :
    SublinearExponent (fun n => 2^(5+51200*(growthScale n)^20)) := by
  simpa [Nat.add_comm] using exponential_scale_sublinear 51200 20 5

/-- The logarithmic support cost is sublinear even after multiplication
by an arbitrary fixed polynomial in the coupled scale. -/
theorem logarithmic_support_sublinear (C d : Nat) :
    SublinearExponent (fun n => C*(growthScale n)^d*((n+2).log2+1)) := by
  intro q
  obtain ⟨S,hS⟩ := polynomial_le_two_pow_eventually (4*q*C) (d+1)
  refine ⟨2^(max 3 S), ?_⟩
  intro n hn
  let L := (n+2).log2
  have hL : max 3 S ≤ L := (Nat.le_log2 (by omega)).2 (by omega)
  have h3 : 3 ≤ L := Nat.le_trans (Nat.le_max_left _ _) hL
  have hscale : growthScale n ≤ L := by
    unfold growthScale
    exact Nat.max_le.2 ⟨h3, Nat.log2_le_self L⟩
  have h1 : L+1 ≤ 2*L := by omega
  have hprod := Nat.mul_le_mul (Nat.pow_le_pow_left hscale d) h1
  have hm := Nat.mul_le_mul_left (2*q*C) hprod
  have he : 2*q*C*(L^d*(2*L)) = (4*q*C)*L^(d+1) := by
    rw [Nat.pow_succ]
    simp only [show (4:Nat)=2*2 by decide]
    ac_rfl
  rw [he] at hm
  have hbound := Nat.le_trans (Nat.le_trans hm (hS L (Nat.le_trans (Nat.le_max_right _ _) hL)))
    (Nat.log2_self_le (n:=n+2) (by omega))
  have hlarge : 2 ≤ n := Nat.le_trans
    (Nat.pow_le_pow_of_le (a:=2) (by decide) (show 1 ≤ max 3 S by omega)) hn
  change q*(C*growthScale n^d*(L+1)) ≤ n
  rw [show 2*q*C*(growthScale n^d*(L+1)) = 2*(q*(C*growthScale n^d*(L+1))) by ac_rfl] at hbound
  omega

/-- A log-polynomial is eventually dominated by its positive argument.
Used below for the principal rate after the quadratic density factor. -/
theorem logPolynomial_eventually_le (C d : Nat) :
    ∃ S : Nat, ∀ s ≥ S, C*(s.log2+1)^d ≤ s := by
  obtain ⟨T,hT⟩ := polynomial_le_two_pow_eventually (C*2^d) d
  refine ⟨2^(max 1 T), ?_⟩
  intro s hs
  have hspos : s ≠ 0 := by have h := Nat.two_pow_pos (max 1 T); omega
  have hL : max 1 T ≤ s.log2 := (Nat.le_log2 hspos).2 hs
  have h1 : s.log2+1 ≤ 2*s.log2 := by omega
  calc
    C*(s.log2+1)^d ≤ C*(2*s.log2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (C*2^d)*s.log2^d := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 2^s.log2 := hT _ (Nat.le_trans (Nat.le_max_right _ _) hL)
    _ ≤ s := Nat.log2_self_le hspos

/-- Integer rate envelope: even using the coarse M=O(s²), a fixed
multiple of s⁴(1+log₂ s) divided by s⁵ tends to zero. -/
theorem principal_rate_eventually (C q : Nat) :
    ∃ S : Nat, ∀ s ≥ S, q*(C*s^4*(s.log2+1)) ≤ s^5 := by
  obtain ⟨S,hS⟩ := logPolynomial_eventually_le (q*C) 1
  refine ⟨S, fun s hs => ?_⟩
  have h := hS s hs
  rw [Nat.pow_one] at h
  calc
    q*(C*s^4*(s.log2+1)) = s^4*((q*C)*(s.log2+1)) := by ac_rfl
    _ ≤ s^4*s := Nat.mul_le_mul_left _ h
    _ = s^5 := rfl

#print axioms polynomial_le_two_pow_eventually
#print axioms growthScale_eventually_ge
#print axioms exponential_scale_sublinear
#print axioms sublinearExponent_mono
#print axioms sublinearExponent_add
#print axioms scheduled_slack_envelope_sublinear
#print axioms logarithmic_support_sublinear
#print axioms logPolynomial_eventually_le
#print axioms principal_rate_eventually
/-- A vanishing nonnegative rational rate times n, rounded upward by
one, is sublinear. This charges rounding rather than silently dropping it. -/
theorem scaledDivision_sublinear (A B : Nat → Nat)
    (hB : ∀ n, 0 < B n)
    (hRate : ∀ q : Nat, ∃ N : Nat, ∀ n ≥ N, q*A n ≤ B n) :
    SublinearExponent (fun n => n*A n / B n+1) := by
  intro q
  obtain ⟨N,hN⟩ := hRate (2*q)
  refine ⟨max N (2*q), fun n hn => ?_⟩
  have h := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hq := Nat.le_trans (Nat.le_max_right N (2*q)) hn
  have hdiv := Nat.div_mul_le_self (n*A n) (B n)
  have h1 := Nat.mul_le_mul_left (2*q) hdiv
  have h2 := Nat.mul_le_mul_left n h
  have hm : (2*q*(n*A n/B n))*B n ≤ n*B n := by
    calc
      _ = 2*q*(n*A n/B n*B n) := by ac_rfl
      _ ≤ 2*q*(n*A n) := h1
      _ = n*(2*q*A n) := by ac_rfl
      _ ≤ n*B n := h2
  have hh : 2*q*(n*A n/B n) ≤ n := Nat.le_of_mul_le_mul_right hm (hB n)
  simp only [Nat.two_mul, Nat.add_mul] at hh
  change q*(n*A n/B n+1) ≤ n
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- Rounded integer principal exponent, uniformly in n for fixed C. -/
theorem scheduled_principal_sublinear (C : Nat) :
    SublinearExponent (fun n => n*(C*(growthScale n)^4*((growthScale n).log2+1)) /
      (growthScale n)^5+1) := by
  apply scaledDivision_sublinear
  · intro n
    exact Nat.pow_pos (by unfold growthScale; omega)
  · intro q
    obtain ⟨S,hS⟩ := principal_rate_eventually C q
    refine ⟨2^(2^(max 3 S)), fun n hn => hS _ ?_⟩
    exact Nat.le_trans (Nat.le_max_right 3 S)
      (Nat.le_trans (growthScale_eventually_ge S n hn) (Nat.le_max_right _ _))

/-- The sparsification exponent includes its own rounded reciprocal rate. -/
theorem scheduled_sparse_rate_sublinear :
    SublinearExponent (fun n => n/growthScale n+1) := by
  have h := scaledDivision_sublinear (fun _ => 1) growthScale
    (fun n => by unfold growthScale; omega) (by
      intro q
      refine ⟨2^(2^(max 3 q)), fun n hn => ?_⟩
      simp only [Nat.mul_one]
      unfold growthScale
      exact Nat.le_trans (Nat.le_max_right 3 q)
        (Nat.le_trans (growthScale_eventually_ge q n hn) (Nat.le_max_right _ _)))
  simpa only [Nat.mul_one] using h

/-- Sum of all four uniform growth envelopes, with fixed constants.
This is an exponent limit, not an upper bound on any machine runtime. -/
theorem scheduled_combined_envelope_sublinear (C D d : Nat) :
    SublinearExponent (fun n => (n/growthScale n+1) +
      (n*(C*(growthScale n)^4*((growthScale n).log2+1))/(growthScale n)^5+1) +
      2^(5+51200*(growthScale n)^20) + D*(growthScale n)^d*((n+2).log2+1)) :=
  sublinearExponent_add
    (sublinearExponent_add
      (sublinearExponent_add scheduled_sparse_rate_sublinear (scheduled_principal_sublinear C))
      scheduled_slack_envelope_sublinear)
    (logarithmic_support_sublinear D d)

#print axioms scaledDivision_sublinear
#print axioms scheduled_principal_sublinear
#print axioms scheduled_sparse_rate_sublinear
#print axioms scheduled_combined_envelope_sublinear
end GIR.Complexity
