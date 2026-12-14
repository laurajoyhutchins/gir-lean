import GIR.RobustRetrieval.Binomial
import GIR.Foundations.RetrievalParameters

/-! Constructive advice-budget bound for Theorem 8. A discrete binomial
ratio proof avoids analytic tails and does not enumerate the database. -/
namespace GIR.RobustRetrieval

/-- A scaled inequality on consecutive binomial coefficients. -/
theorem adjacent_scaled (n j a b : Nat)
    (h : a*(j+1) ≤ b*(n-j)) : a*binom n j ≤ b*binom n (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j+1)
  calc
    (a*binom n j)*(j+1) = (a*(j+1))*binom n j := by ac_rfl
    _ ≤ (b*(n-j))*binom n j := Nat.mul_le_mul_right _ h
    _ = b*(binom n j*(n-j)) := by ac_rfl
    _ = b*(binom n (j+1)*(j+1)) := by rw [adjacent]
    _ = (b*binom n (j+1))*(j+1) := by ac_rfl

theorem middle_step (k j : Nat) (h : j < k) :
    binom (2*k) j ≤ binom (2*k) (j+1) := by
  simpa using adjacent_scaled (2*k) j 1 1 (by simp; omega)

theorem middle_mono (k j r : Nat) (h : j+r ≤ k) :
    binom (2*k) j ≤ binom (2*k) (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    exact Nat.le_trans (ih (by omega)) (middle_step k (j+r) (by omega))

theorem binomSum_le_last (k d : Nat) (h : d ≤ k) :
    binomSum (2*k) d ≤ (d+1)*binom (2*k) d := by
  induction d with
  | zero => simp [binomSum,binom_zero]
  | succ d ih =>
    rw [binomSum]
    have hm := middle_step k d (by omega)
    calc
      binomSum (2*k) d + binom (2*k) (d+1) ≤
          (d+1)*binom (2*k) d + binom (2*k) (d+1) :=
        Nat.add_le_add_right (ih (by omega)) _
      _ ≤ (d+1)*binom (2*k) (d+1) + binom (2*k) (d+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _
      _ = (d+1+1)*binom (2*k) (d+1) := by simp only [Nat.add_mul, Nat.one_mul]

/-- In the lower tail, before the midpoint minus m, each coefficient grows
by at least (q+1)/q, for k=q*(2*m). -/
theorem tail_step (q m k j : Nat) (hk : k = q*(2*m)) (hj : j+1+m ≤ k) :
    (q+1)*binom (2*k) j ≤ q*binom (2*k) (j+1) := by
  apply adjacent_scaled
  calc
    (q+1)*(j+1) = q*(j+1)+(j+1) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ q*(j+1)+q*(2*m) := Nat.add_le_add_left (by omega) _
    _ = q*((j+1)+2*m) := by exact (Nat.mul_add q (j+1) (2*m)).symm
    _ ≤ q*(2*k-j) := Nat.mul_le_mul_left _ (by omega)

theorem tail_steps (q m k j r : Nat) (hk : k = q*(2*m)) (hj : j+r+m ≤ k) :
    (q+1)^r * binom (2*k) j ≤ q^r * binom (2*k) (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h0 := Nat.mul_le_mul_left (q+1) (ih (by omega))
    have h1 := Nat.mul_le_mul_left (q^r) (tail_step q m k (j+r) hk (by omega))
    calc
      (q+1)^(r+1)*binom (2*k) j = (q+1)*((q+1)^r*binom (2*k) j) := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ (q+1)*(q^r*binom (2*k) (j+r)) := h0
      _ = q^r*((q+1)*binom (2*k) (j+r)) := by ac_rfl
      _ ≤ q^r*(q*binom (2*k) (j+r+1)) := h1
      _ = q^(r+1)*binom (2*k) (j+(r+1)) := by rw [Nat.pow_succ]; ac_rfl

/-- A finite Bernoulli inequality, proved over natural numbers. -/
theorem bernoulli_nat (q r : Nat) : (q+r)*q^r ≤ q*(q+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      (q+(r+1))*q^(r+1) = ((q+r+1)*q)*q^r := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((q+r)*(q+1))*q^r := by
        apply Nat.mul_le_mul_right
        rw [Nat.mul_add, Nat.add_mul (q+r) 1, Nat.mul_one, Nat.one_mul]
        omega
      _ = ((q+r)*q^r)*(q+1) := by ac_rfl
      _ ≤ (q*(q+1)^r)*(q+1) := Nat.mul_le_mul_right _ ih
      _ = q*(q+1)^(r+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem block_growth (q : Nat) (hq : 0 < q) : 2*q^q ≤ (q+1)^q := by
  apply Nat.le_of_mul_le_mul_left _ hq
  have h := bernoulli_nat q q
  calc
    q*(2*q^q) = (q+q)*q^q := by rw [← Nat.mul_assoc]; congr 1; omega
    _ ≤ q*(q+1)^q := h

/-- q*t tail steps give at least t doublings relative to the middle. -/
theorem tail_decay (q t k j : Nat) (hq : 0 < q) (hk : k = q*(2*(q*t)))
    (hj : j+2*(q*t) ≤ k) : 2^t*binom (2*k) j ≤ binom (2*k) k := by
  let m := q*t
  have hsteps := tail_steps q m k j m hk (by dsimp [m] at *; omega)
  have hg : 2^t*q^m ≤ (q+1)^m := by
    dsimp [m]
    rw [Nat.pow_mul q q t, Nat.pow_mul (q+1) q t, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (block_growth q hq) t
  have h1 := Nat.le_trans (Nat.mul_le_mul_right (binom (2*k) j) hg) hsteps
  have hjm : j+m ≤ k := by dsimp [m] at *; omega
  have hmid := middle_mono k (j+m) (k-(j+m)) (by omega)
  rw [Nat.add_sub_of_le hjm] at hmid
  have h2 := Nat.mul_le_mul_left (q^m) hmid
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hq : 0 < q^m)
  calc
    q^m*(2^t*binom (2*k) j) = (2^t*q^m)*binom (2*k) j := by ac_rfl
    _ ≤ q^m*binom (2*k) (j+m) := h1
    _ ≤ q^m*binom (2*k) k := h2

def cutoffForWidth (p q k : Nat) : Nat := k - (p*k/q) - 1

def universalD (p q : Nat) : Nat := universalK q - (p*universalK q/q) - 1

/-- Polynomial factors in the packet budget are dominated by the
number of doublings. This proof uses only integer powers and log2. -/
theorem budget_polynomial (q : Nat) (hq : 0 < q) :
    q*universalK q*packetWidth (universalK q) ≤ 2^(retrievalDoublings q) := by
  let a := q.log2+1
  let k := universalK q
  have ha : 0 < a := by dsimp [a]; omega
  have hq2 : q ≤ 2^a := Nat.le_of_lt ((Nat.log2_lt (by omega : q ≠ 0)).mp (by dsimp [a]; omega))
  have ha2 : a ≤ 2^a := Nat.le_of_lt Nat.lt_two_pow_self
  have hk : k ≤ 64*q*q*a := by
    calc
      k ≤ widthForDoublings q (32*a) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_left q (retrievalDoublings_le q)))
      _ = _ := by unfold widthForDoublings; grind [Nat.mul_assoc,Nat.mul_comm]
  have hkp : 0 < k := universalK_pos q hq
  have hwidth : packetWidth k ≤ 3*k := by unfold packetWidth; omega
  have hk2 : k ≤ 2^(6+3*a) := by
    calc
      k ≤ 64*q*q*a := hk
      _ ≤ 64*(2^a)*(2^a)*(2^a) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hq2) hq2) ha2
      _ = 2^(6+3*a) := by
        have he : 6+3*a = 6+a+a+a := by omega
        rw [he, Nat.pow_add 2 (6+a+a) a, Nat.pow_add 2 (6+a) a, Nat.pow_add 2 6 a]
  change q*k*packetWidth k ≤ 2^(14+7*a)
  calc
    q*k*packetWidth k ≤ q*k*(3*k) := Nat.mul_le_mul_left _ hwidth
    _ ≤ 2^a * 2^(6+3*a) * (3*2^(6+3*a)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hq2 hk2) (Nat.mul_le_mul_left 3 hk2)
    _ ≤ 2^a * 2^(6+3*a) * (4*2^(6+3*a)) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (by decide)
    _ = 2^(14+7*a) := by
      have he : 14+7*a = a+(6+3*a)+(2+(6+3*a)) := by omega
      rw [he, Nat.pow_add 2 (a+(6+3*a)) (2+(6+3*a)),
        Nat.pow_add 2 a (6+3*a), Nat.pow_add 2 2 (6+3*a)]


/-- A width is admissible whenever its chosen tail doublings cover its
own packet prefactor. The proof does not assume the default width. -/
theorem budgetForDoublings (p q t : Nat) (hp : 0 < p) (hq : 2*p < q)
    (ht : 0 < t)
    (hpacket : q*widthForDoublings q t*packetWidth (widthForDoublings q t) ≤ p*2^t) :
    compactBudgetOK (widthForDoublings q t)
      (cutoffForWidth p q (widthForDoublings q t)) p q = true := by
  let m := q*t
  let k := widthForDoublings q t
  let d := cutoffForWidth p q k
  have hq0 : 0 < q := by omega
  have hm : 0 < m := Nat.mul_pos hq0 ht
  have hk : k = q*(2*m) := rfl
  have hk0 : 0 < k := by rw [hk]; exact Nat.mul_pos hq0 (by omega)
  have hgap : p*k/q = p*(2*m) := by
    rw [hk, ← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ hq0]
  have hlt : p*(2*m) < k := by
    rw [hk]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hd : d = k-p*(2*m)-1 := by
    change k-p*k/q-1 = _
    rw [hgap]
  have hgaplo : 2*m ≤ p*(2*m) := by
    simpa using Nat.mul_le_mul_right (2*m) (show 1 ≤ p by omega)
  have hdlt : d < k := by omega
  have hdgap : d+2*m ≤ k := by omega
  have htail := tail_decay q t k d hq0 hk hdgap
  have hsum := binomSum_le_last k d (by omega)
  have hbudget : q*(binomSum (2*k) d*packetWidth k) ≤ p*binom (2*k) k := by
    calc
      q*(binomSum (2*k) d*packetWidth k) ≤
          q*(((d+1)*binom (2*k) d)*packetWidth k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum)
      _ = (q*(d+1)*packetWidth k)*binom (2*k) d := by ac_rfl
      _ ≤ (q*k*packetWidth k)*binom (2*k) d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ ≤ (p*2^t)*binom (2*k) d := Nat.mul_le_mul_right _ hpacket
      _ = p*(2^t*binom (2*k) d) := by ac_rfl
      _ ≤ p*binom (2*k) k := Nat.mul_le_mul_left p htail
  have hdist : (q-p)*k ≤ q*(d+1) := by
    have hde : d+1 = k-p*(2*m) := by omega
    rw [hde, Nat.sub_mul, Nat.mul_sub, hk]
    -- Exact floor convention: k is a multiple of q.
    have he : p*(q*(2*m)) = q*(p*(2*m)) := by ac_rfl
    rw [he]
    exact Nat.le_refl _
  unfold compactBudgetOK
  rw [statsRun_correct, statsRun_correct]
  exact decide_eq_true ⟨hk0,hp,hq,hdlt,hbudget,hdist⟩

/-- The uniform default is one instance of the parameterized budget theorem. -/
theorem universal_budget (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    compactBudgetOK (universalK q) (universalD p q) p q = true :=
  budgetForDoublings p q (retrievalDoublings q) hp hq
    (by unfold retrievalDoublings; omega)
    ((budget_polynomial q (by omega)).trans
      (Nat.le_mul_of_pos_left _ hp))

theorem universal_advice_bound (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    budgetOK (universalK q) (universalD p q) p q = true := by
  rw [← compactBudgetOK_eq]
  exact universal_budget p q hp hq

/-- The actual serialized advice, not an abstract table estimate, obeys
    the universal bit budget. -/
theorem universal_packet_bound (p q : Nat) (hp : 0 < p) (hq : 2*p < q)
    (value : Mask → Int) :
    q*(encodeAdvice (universalK q) (universalD p q) value).length ≤
      p*(addresses (universalK q)).length := by
  rw [encodeAdvice_length]
  exact (budgetOK_spec _ _ _ _ (universal_advice_bound p q hp hq)).1

/-- Guaranteed valid parameters with exact length and locality, no search
    over addresses and no proof-side choice. -/
structure Parameters (p q : Nat) where
  k : Nat
  d : Nat
  admitted : compactBudgetOK k d p q = true

/-- Alternative widths are executable data with a certificate, not an
unchecked numeric tuning option. -/
def parametersForDoublings (p q t : Nat) (hp : 0 < p) (hq : 2*p < q)
    (ht : 0 < t)
    (hpacket : q*widthForDoublings q t*packetWidth (widthForDoublings q t) ≤ p*2^t) :
    Parameters p q :=
  ⟨widthForDoublings q t,cutoffForWidth p q (widthForDoublings q t),
    budgetForDoublings p q t hp hq ht hpacket⟩

def parametersRun (p q : Nat) (hp : 0 < p) (hq : 2*p < q) : Parameters p q :=
  parametersForDoublings p q (retrievalDoublings q) hp hq
    (by unfold retrievalDoublings; omega)
    ((budget_polynomial q (by omega)).trans
      (Nat.le_mul_of_pos_left _ hp))

theorem parameters_packet_bound {p q : Nat} (a : Parameters p q) (value : Mask → Int) :
    q*(encodeAdvice a.k a.d value).length ≤ p*(addresses a.k).length := by
  rw [encodeAdvice_length]
  have ha := a.admitted
  rw [compactBudgetOK_eq] at ha
  exact (budgetOK_spec _ _ _ _ ha).1

theorem parameters_far {p q : Nat} (a : Parameters p q) (s t : Mask)
    (hs : s ∈ addresses a.k) (ht : t ∈ addresses a.k) (hr : a.d < miss s t) :
    (q-p)*(2*a.k) ≤ q*hamming s t := by
  have ha := a.admitted
  rw [compactBudgetOK_eq] at ha
  exact budget_far _ _ _ _ ha s t hs ht hr

theorem parameters_nonempty {p q : Nat} (a : Parameters p q) :
    0 < (addresses a.k).length := by
  rw [addresses_length]
  exact binom_pos _ _ (by omega)

example : (parametersRun 1 3 (by decide) (by decide)).k = 504 := by decide
example : (parametersRun 1 3 (by decide) (by decide)).d = 335 := by decide

-- A smaller, independently admissible width can be supplied directly.
example : (parametersForDoublings 1 3 20 (by decide) (by decide)
    (by decide) (by decide)).k = 360 := by decide

example : (parametersForDoublings 2 5 23 (by decide) (by decide)
    (by decide) (by decide)).d = 689 := by decide

#print axioms universal_packet_bound
#print axioms parameters_packet_bound
#print axioms parameters_far
#print axioms parameters_nonempty
#print axioms tail_decay
#print axioms budget_polynomial
#print axioms budgetForDoublings
#print axioms universal_budget
#print axioms universal_advice_bound

end GIR.RobustRetrieval
