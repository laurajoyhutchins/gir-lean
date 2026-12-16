import GIR.RobustRetrieval.Binomial
import GIR.Foundations.RetrievalParameters
import Mathlib.Tactic.Ring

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

/-- Up to the cutoff k-m, consecutive coefficients grow by at
least (q+1)/(q-1), the ratio controlling the geometric prefix. -/
theorem prefix_ratio (q m k j : Nat) (_hq : 0 < q)
    (hk : k = q*m) (hj : j+1+m ≤ k) :
    (q+1)*binom (2*k) j ≤ (q-1)*binom (2*k) (j+1) := by
  have hcap : (q-1)*m = k-m := by
    rw [Nat.sub_mul,Nat.one_mul,← hk]
  have hcap' : (q+1)*m = k+m := by
    rw [Nat.add_mul,Nat.one_mul,← hk]
  apply adjacent_scaled
  calc
    (q+1)*(j+1) ≤ (q+1)*((q-1)*m) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (q-1)*((q+1)*m) := by ac_rfl
    _ ≤ (q-1)*(2*k-j) := Nat.mul_le_mul_left _ (by omega)

/-- Geometric prefix bound, expressed without rational arithmetic.
The cutoff has a uniform effective number of terms at most (q+1)/2,
independent of k and the number of binomial coefficients. -/
theorem binomSum_le_geometric (q m k d : Nat) (hq : 0 < q)
    (hk : k = q*m) (hd : d+m ≤ k) :
    2*binomSum (2*k) d ≤ (q+1)*binom (2*k) d := by
  induction d with
  | zero => simp only [binomSum,binom_zero]; omega
  | succ d ih =>
    have hprev := ih (by omega)
    have hratio := prefix_ratio q m k d hq hk (by omega)
    rw [binomSum,Nat.mul_add]
    calc
      _ ≤ (q+1)*binom (2*k) d+2*binom (2*k) (d+1) :=
        Nat.add_le_add_right hprev _
      _ ≤ (q-1)*binom (2*k) (d+1)+2*binom (2*k) (d+1) :=
        Nat.add_le_add_right hratio _
      _ = (q+1)*binom (2*k) (d+1) := by
        rw [← Nat.add_mul,show q-1+2 = q+1 by omega]

/-- Pair the adjacent ratios with positive denominators a,b from
opposite ends of the last m steps. Their numerator product is
ab+m(2k+1), and ab≤k². Since k=qm, the paired growth is ≥(q+2)/q. -/
theorem paired_ratio (q m k a b : Nat) (hk : k = q*m)
    (ha : 0 < a) (hb : 0 < b) (hak : a ≤ k) (hbk : b ≤ k)
    (hs : a+b+m = 2*k+1) :
    (q+2)*binom (2*k) (a-1)*binom (2*k) (b-1) ≤
      q*binom (2*k) a*binom (2*k) b := by
  have hprod : a*b ≤ k*k := Nat.mul_le_mul hak hbk
  have hratio : (q+2)*(a*b) ≤ q*((b+m)*(a+m)) := by
    calc
      _ = q*(a*b)+2*(a*b) := by ring
      _ ≤ q*(a*b)+2*(k*k) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hprod) _
      _ ≤ q*(a*b)+k*(2*k+1) := by
        apply Nat.add_le_add_left
        have hh := Nat.mul_le_mul_left k (show 2*k ≤ 2*k+1 by omega)
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
      _ = q*((b+m)*(a+m)) := by
        rw [show q*((b+m)*(a+m)) = q*(a*b)+(q*m)*(a+b+m) by ring, ← hk,hs]
  have hA := adjacent (2*k) (a-1)
  rw [show a-1+1 = a by omega,show 2*k-(a-1) = b+m by omega] at hA
  have hB := adjacent (2*k) (b-1)
  rw [show b-1+1 = b by omega,show 2*k-(b-1) = a+m by omega] at hB
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha hb)
  calc
    ((q+2)*binom (2*k) (a-1)*binom (2*k) (b-1))*(a*b) =
      ((q+2)*(a*b))*(binom (2*k) (a-1)*binom (2*k) (b-1)) := by ac_rfl
    _ ≤ (q*((b+m)*(a+m)))*(binom (2*k) (a-1)*binom (2*k) (b-1)) :=
      Nat.mul_le_mul_right _ hratio
    _ = q*((binom (2*k) (a-1)*(b+m))*(binom (2*k) (b-1)*(a+m))) := by ac_rfl
    _ = (q*binom (2*k) a*binom (2*k) b)*(a*b) := by rw [← hA,← hB]; ac_rfl

/-- Sweep the entire final m-step interval in both directions.
The overlap is intentional: at r=m the inequality is squared, so
there is no parity restriction on m. -/
theorem paired_steps (q m k r : Nat) (hk : k = q*m)
    (hm : m ≤ k) (hr : r ≤ m) :
    (q+2)^r*binom (2*k) (k-m)*binom (2*k) (k-r) ≤
      q^r*binom (2*k) (k-m+r)*binom (2*k) k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    let a := k-m+r+1
    let b := k-r
    have hpair := paired_ratio q m k a b hk
      (by dsimp [a]; omega) (by dsimp [b]; omega)
      (by dsimp [a]; omega) (by dsimp [b]; omega)
      (by dsimp [a,b]; omega)
    have hpair' : (q+2)*binom (2*k) (k-m+r)*binom (2*k) (k-(r+1)) ≤
        q*binom (2*k) (k-m+r+1)*binom (2*k) (k-r) := by
      have ha : a-1 = k-m+r := rfl
      have hb : b-1 = k-(r+1) := by dsimp [b]; omega
      rw [ha,hb] at hpair
      exact hpair
    have hpos := binom_pos (2*k) (k-r) (by omega)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = ((q+2)^r*binom (2*k) (k-m)*binom (2*k) (k-r))*
          ((q+2)*binom (2*k) (k-(r+1))) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (q^r*binom (2*k) (k-m+r)*binom (2*k) k)*
          ((q+2)*binom (2*k) (k-(r+1))) := Nat.mul_le_mul_right _ hprev
      _ = (q^r*binom (2*k) k)*
          ((q+2)*binom (2*k) (k-m+r)*binom (2*k) (k-(r+1))) := by ac_rfl
      _ ≤ (q^r*binom (2*k) k)*
          (q*binom (2*k) (k-m+r+1)*binom (2*k) (k-r)) :=
        Nat.mul_le_mul_left _ hpair'
      _ = _ := by rw [Nat.pow_succ,show k-m+(r+1) = k-m+r+1 by omega]; ac_rfl

/-- Square cancellation over naturals; no floating-point or logarithmic
approximation is used in the packet theorem. -/
theorem square_le_imp_le (a b : Nat) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hn
  have hlt : b < a := by omega
  have hpos : 0 < a := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hlt hpos
  have hh' := Nat.mul_le_mul_left b (Nat.le_of_lt hlt)
  rw [Nat.pow_two,Nat.pow_two] at h
  omega

def cutoffForWidth (p q k : Nat) : Nat := k - (p*k/q) - 1

def universalD (p q : Nat) : Nat := universalK q - (p*universalK q/q) - 1

/-- Direct packet admissibility from the full-interval squared ratio.
The gap is arbitrary, not constrained to a multiple of q. -/
theorem budgetForGap (p q m : Nat) (hp : 0 < p) (hq : 2*p < q)
    (hm : 0 < m) (hpacket : gapFits q m) :
    compactBudgetOK (widthForGap q m)
      (cutoffForWidth p q (widthForGap q m)) p q = true := by
  let k := widthForGap q m
  let d := cutoffForWidth p q k
  have hq0 : 0 < q := by omega
  have hk : k = q*m := rfl
  have hk0 : 0 < k := by rw [hk]; exact Nat.mul_pos hq0 (by omega)
  have hgap : p*k/q = p*m := by
    rw [hk, ← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ hq0]
  have hlt : p*m < k := by
    rw [hk]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hd : d = k-p*m-1 := by
    change k-p*k/q-1 = _
    rw [hgap]
  have hgaplo : m ≤ p*m := by
    simpa using Nat.mul_le_mul_right m (show 1 ≤ p by omega)
  have hdlt : d < k := by omega
  have hdgap : d+m ≤ k := by omega
  have hmk : m ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_left _ hq0
  have hpair := paired_steps q m k m hk hmk (Nat.le_refl _)
  rw [Nat.sub_add_cancel hmk] at hpair
  have hd' : d ≤ k-m := by omega
  have hmono := middle_mono k d (k-m-d) (by omega)
  rw [Nat.add_sub_of_le hd'] at hmono
  have htail : (q+2)^m*binom (2*k) d^2 ≤ q^m*binom (2*k) k^2 := by
    calc
      _ ≤ (q+2)^m*binom (2*k) (k-m)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono 2)
      _ = (q+2)^m*binom (2*k) (k-m)*binom (2*k) (k-m) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ q^m*binom (2*k) k*binom (2*k) k := hpair
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  have hscaled : packetPrefactor q m * binom (2*k) d ≤ 2*binom (2*k) k := by
    apply square_le_imp_le
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hq0 : 0 < q^m)
    unfold gapFits at hpacket
    calc
      _ = ((packetPrefactor q m)^2*q^m)*binom (2*k) d^2 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (4*(q+2)^m)*binom (2*k) d^2 := Nat.mul_le_mul_right _ hpacket
      _ = 4*((q+2)^m*binom (2*k) d^2) := by ac_rfl
      _ ≤ 4*(q^m*binom (2*k) k^2) := Nat.mul_le_mul_left _ htail
      _ = _ := by rw [Nat.mul_pow]; ring
  have hsum := binomSum_le_geometric q m k d hq0 hk hdgap
  have hbudget : q*(binomSum (2*k) d*packetWidth k) ≤ p*binom (2*k) k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2*(q*(binomSum (2*k) d*packetWidth k)) =
          (q*packetWidth k)*(2*binomSum (2*k) d) := by ac_rfl
      _ ≤ (q*packetWidth k)*((q+1)*binom (2*k) d) :=
        Nat.mul_le_mul_left _ hsum
      _ = packetPrefactor q m*binom (2*k) d := by
        change (q*(2*k+1))*((q+1)*binom (2*k) d) =
          (q*(q+1)*(2*k+1))*binom (2*k) d
        ac_rfl
      _ ≤ 2*binom (2*k) k := hscaled
      _ ≤ 2*(p*binom (2*k) k) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
  have hdist : (q-p)*k ≤ q*(d+1) := by
    have hde : d+1 = k-p*m := by omega
    rw [hde, Nat.sub_mul, Nat.mul_sub, hk]
    -- Exact floor convention: k is a multiple of q.
    have he : p*(q*m) = q*(p*m) := by ac_rfl
    rw [he]
  unfold compactBudgetOK
  rw [statsRun_correct, statsRun_correct]
  exact decide_eq_true ⟨hk0,hp,hq,hdlt,hbudget,hdist⟩

/-- The uniform default is one instance of the parameterized budget theorem. -/
theorem universal_budget (p q : Nat) (hp : 0 < p) (hq : 2*p < q) :
    compactBudgetOK (universalK q) (universalD p q) p q = true :=
  budgetForGap p q (retrievalGap q) hp hq
    (retrievalGap_pos q) (retrievalGap_admissible q)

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
def parametersForGap (p q m : Nat) (hp : 0 < p) (hq : 2*p < q)
    (hm : 0 < m) (hpacket : gapFits q m) : Parameters p q :=
  ⟨widthForGap q m,cutoffForWidth p q (widthForGap q m),
    budgetForGap p q m hp hq hm hpacket⟩

def parametersRun (p q : Nat) (hp : 0 < p) (hq : 2*p < q) : Parameters p q :=
  parametersForGap p q (retrievalGap q) hp hq
    (retrievalGap_pos q) (retrievalGap_admissible q)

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
example : (parametersRun 1 3 (by decide) (by decide)).k = 81 := by
  change widthForGap 3 (retrievalGap 3) = 81
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
example : (parametersRun 1 3 (by decide) (by decide)).d = 53 := by
  change cutoffForWidth 1 3 (widthForGap 3 (retrievalGap 3)) = 53
  decide

-- Independently admissible gaps need not be multiples of q.
example : (parametersForGap 1 3 28 (by decide) (by decide)
    (by decide) (by decide)).k = 84 := by decide

#print axioms universal_packet_bound
#print axioms parameters_packet_bound
#print axioms parameters_far
#print axioms parameters_nonempty
#print axioms prefix_ratio
#print axioms binomSum_le_geometric
#print axioms paired_ratio
#print axioms paired_block_growth
#print axioms paired_steps
#print axioms budgetForGap
#print axioms universal_budget
#print axioms universal_advice_bound

end GIR.RobustRetrieval
