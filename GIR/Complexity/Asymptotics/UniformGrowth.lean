import GIR.Complexity.Parameters.Scale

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

theorem scheduleScale_eventually_ge (S : Nat) :
    ∀ n ≥ 2^(2^(max 3 S)), max 3 S ≤ (n+2).log2.log2 := by
  intro n hn
  have h1 : 2^(max 3 S) ≤ (n+2).log2 :=
    (Nat.le_log2 (by omega)).2 (by omega)
  have hp : 0 < 2^(max 3 S) := Nat.two_pow_pos _
  exact (Nat.le_log2 (by omega)).2 h1

/-- The old logarithmic floor and the new dyadic root both have their
21st powers below log₂(n+2), eventually. -/
theorem scheduleScale_power_le_log_eventually :
    ∃ N : Nat, ∀ n ≥ N, (scheduleScale n)^21 ≤ (n+2).log2 := by
  obtain ⟨S,hS⟩ := polynomial_le_two_pow_eventually 1 21
  refine ⟨2^(2^(max 3 S)),?_⟩
  intro n hn
  let L := (n+2).log2
  have hscale := scheduleScale_eventually_ge S n hn
  change max 3 S ≤ L.log2 at hscale
  have h3 : 3 ≤ L.log2 := (Nat.le_max_left _ _).trans hscale
  have hL : L ≠ 0 := by
    have h := Nat.log2_le_self L
    omega
  have hbase : L.log2^21 ≤ L := by
    have hp := hS L.log2 ((Nat.le_max_right _ _).trans hscale)
    rw [Nat.one_mul] at hp
    exact hp.trans (Nat.log2_self_le hL)
  have hroot := scheduleScale_dyadic_power_le_log n
  change (2^(L.log2/21))^21 ≤ L at hroot
  change (max (max 3 L.log2) (2^(L.log2/21)))^21 ≤ L
  rw [Nat.max_eq_right h3]
  rcases Nat.le_total L.log2 (2^(L.log2/21)) with h | h
  · rw [Nat.max_eq_right h]
    exact hroot
  · rw [Nat.max_eq_left h]
    exact hbase

/-- The schedule supports all fixed polynomial slack degrees at most 20.
The old unrestricted-degree statement would be false for a power-root
scale, so the admissible degree is part of this theorem's interface. -/
theorem exponential_scale_sublinear (C d D : Nat) (hd : d ≤ 20) :
    SublinearExponent (fun n => 2^(C*(scheduleScale n)^d+D)) := by
  intro q
  obtain ⟨N,hN⟩ := scheduleScale_power_le_log_eventually
  let S := C+D+q+1
  refine ⟨max N (2^(2^(max 3 S))),?_⟩
  intro n hn
  let s := scheduleScale n
  have hlog : s^21 ≤ (n+2).log2 := hN n ((Nat.le_max_left _ _).trans hn)
  have hscale := scheduleScale_eventually_ge S n ((Nat.le_max_right _ _).trans hn)
  have hs : S ≤ s := (Nat.le_max_right _ _).trans (hscale.trans (scheduleScale_ge_loglog n))
  have hp : 1 ≤ s^d := Nat.one_le_pow _ _ (by have := scheduleScale_ge n; omega)
  have hdPow : s^d ≤ s^20 := Nat.pow_le_pow_of_le
    (by have := scheduleScale_ge n; omega : 1 ≤ s) hd
  have hpoly : C*s^d+D+q+1 ≤ s^21 := by
    calc
      _ ≤ S*s^d := by
        dsimp [S]
        have hm := Nat.mul_le_mul_left (D+q+1) hp
        simp only [Nat.add_mul, Nat.one_mul] at hm ⊢
        omega
      _ ≤ s*s^20 := Nat.mul_le_mul hs hdPow
      _ = s^21 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hexp : 2^(C*s^d+D+q+1) ≤ n+2 :=
    (Nat.pow_le_pow_of_le (a:=2) (by decide) (hpoly.trans hlog)).trans
      (Nat.log2_self_le (by omega))
  have hq : q ≤ 2^q := Nat.le_of_lt Nat.lt_two_pow_self
  have hmul := Nat.mul_le_mul_right (2^(C*s^d+D)) hq
  rw [← Nat.pow_add] at hmul
  rw [Nat.pow_succ, show C*s^d+D+q = q+(C*s^d+D) by omega] at hexp
  have hlarge : 2 ≤ n := by
    have ht : 2^(2^(max 3 S)) ≤ n := (Nat.le_max_right _ _).trans hn
    have h1 : 1 ≤ 2^(max 3 S) := Nat.one_le_two_pow
    exact (Nat.pow_le_pow_of_le (a:=2) (by decide) h1).trans ht
  change q*2^(C*s^d+D) ≤ n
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
    SublinearExponent (fun n => 2^(5+51200*(scheduleScale n)^20)) := by
  simpa [Nat.add_comm] using exponential_scale_sublinear 51200 20 5 (by decide)

/-- The logarithmic support cost is sublinear even after multiplication
by an arbitrary fixed polynomial in the coupled scale. -/
theorem logarithmic_support_sublinear (C d : Nat) :
    SublinearExponent (fun n => C*(scheduleScale n)^d*((n+2).log2+1)) := by
  intro q
  obtain ⟨S,hS⟩ := polynomial_le_two_pow_eventually (4*q*C) (d+1)
  refine ⟨2^(max 3 S), ?_⟩
  intro n hn
  let L := (n+2).log2
  have hL : max 3 S ≤ L := (Nat.le_log2 (by omega)).2 (by omega)
  have h3 : 3 ≤ L := Nat.le_trans (Nat.le_max_left _ _) hL
  have hscale : scheduleScale n ≤ L := by
    exact (scheduleScale_le_log n).trans (by change max 3 L ≤ L; omega)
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
  change q*(C*scheduleScale n^d*(L+1)) ≤ n
  rw [show 2*q*C*(scheduleScale n^d*(L+1)) = 2*(q*(C*scheduleScale n^d*(L+1))) by ac_rfl] at hbound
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
#print axioms scheduleScale_eventually_ge
#print axioms scheduleScale_power_le_log_eventually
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
    SublinearExponent (fun n => n*(C*(scheduleScale n)^4*((scheduleScale n).log2+1)) /
      (scheduleScale n)^5+1) := by
  apply scaledDivision_sublinear
  · intro n
    exact Nat.pow_pos (by unfold scheduleScale; omega)
  · intro q
    obtain ⟨S,hS⟩ := principal_rate_eventually C q
    refine ⟨2^(2^(max 3 S)), fun n hn => hS _ ?_⟩
    exact Nat.le_trans (Nat.le_max_right 3 S)
      (Nat.le_trans (scheduleScale_eventually_ge S n hn) (scheduleScale_ge_loglog n))

/-- The sparsification exponent includes its own rounded reciprocal rate. -/
theorem sparsificationExponent_sublinear :
    SublinearExponent (fun n => n/scheduleScale n+1) := by
  have h := scaledDivision_sublinear (fun _ => 1) scheduleScale
    (fun n => by unfold scheduleScale; omega) (by
      intro q
      refine ⟨2^(2^(max 3 q)), fun n hn => ?_⟩
      simp only [Nat.mul_one]
      exact Nat.le_trans (Nat.le_max_right 3 q)
        (Nat.le_trans (scheduleScale_eventually_ge q n hn) (scheduleScale_ge_loglog n)))
  simpa only [Nat.mul_one] using h

/-- Sum of all four uniform growth envelopes, with fixed constants.
This is an exponent limit, not an upper bound on any machine runtime. -/
theorem scheduled_combined_envelope_sublinear (C D d : Nat) :
    SublinearExponent (fun n => (n/scheduleScale n+1) +
      (n*(C*(scheduleScale n)^4*((scheduleScale n).log2+1))/(scheduleScale n)^5+1) +
      2^(5+51200*(scheduleScale n)^20) + D*(scheduleScale n)^d*((n+2).log2+1)) :=
  sublinearExponent_add
    (sublinearExponent_add
      (sublinearExponent_add sparsificationExponent_sublinear (scheduled_principal_sublinear C))
      scheduled_slack_envelope_sublinear)
    (logarithmic_support_sublinear D d)

#print axioms scaledDivision_sublinear
#print axioms scheduled_principal_sublinear
#print axioms sparsificationExponent_sublinear
#print axioms scheduled_combined_envelope_sublinear
/-- Multiplication by any fixed constant preserves the integer o(n) rate. -/
theorem sublinearExponent_mul (k : Nat) {H : Nat → Nat}
    (hH : SublinearExponent H) : SublinearExponent (fun n => k*H n) := by
  intro q
  obtain ⟨N,hN⟩ := hH (q*k)
  exact ⟨N,fun n hn => by simpa only [Nat.mul_assoc] using hN n hn⟩

private theorem member_le_sum (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · omega
    · have hh := ih h
      omega

/-- Turn the integer o(n) exponent into the final rational-rate envelope.
The finite prefix contributes one constant, independent of the input.
This does not require monotonicity of H or a computable rate witness. -/
theorem sublinearExponent_rational {H : Nat → Nat} (hH : SublinearExponent H)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ B : Nat, ∀ n, H n ≤ B+(p*n+q-1)/q := by
  obtain ⟨N,hN⟩ := hH q
  refine ⟨((List.range N).map H).sum,?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hh := hN n hn
    have hm : n ≤ p*n := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hp
    have hd : H n ≤ (p*n+q-1)/q := by
      apply (Nat.le_div_iff_mul_le hq).2
      rw [Nat.mul_comm (H n) q]
      omega
    omega
  · have hm : H n ∈ (List.range N).map H :=
      List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩
    have hh := member_le_sum _ _ hm
    exact Nat.le_trans hh (Nat.le_add_right _ _)

/-- A single resource envelope in the ambient dimension and encoded input
length implies every rational-rate bound in the acceptance statement.
The input-length hypothesis is satisfied by encodings with a unary header.
No bound on repeated clauses in the raw input is needed. -/
theorem sublinearEnvelope_rational (K d : Nat) {H : Nat → Nat}
    (hH : SublinearExponent H) (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ C : Nat, 0 < C ∧ ∀ n L : Nat, n ≤ L →
      K*(n+L+3)^d*2^(H n) ≤ C*(L+1)^d*2^((p*n+q-1)/q) := by
  obtain ⟨B,hB⟩ := sublinearExponent_rational hH p q hp hq
  refine ⟨(K+1)*3^d*2^B,Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) (Nat.two_pow_pos _),?_⟩
  intro n L hn
  have hx : n+L+3 ≤ 3*(L+1) := by omega
  calc
    _ ≤ (K+1)*(3*(L+1))^d*2^(B+(p*n+q-1)/q) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hx _))
        (Nat.pow_le_pow_right (by decide) (hB n))
    _ = _ := by rw [Nat.mul_pow,Nat.pow_add]; ac_rfl

#print axioms sublinearExponent_mul
#print axioms sublinearExponent_rational
#print axioms sublinearEnvelope_rational
end GIR.Complexity
