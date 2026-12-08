import GIR.Complexity.Polynomial.ClusterCoefficientMass
import GIR.Geography.PreparedView
import GIR.Geography.PreparedSupport

/-! Concrete signed-fold magnitude, including malformed advice lookup
(which returns zero). This bounds all enumerated advice, not only advice
arising from a satisfying assignment. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

/-- Only true coordinates branch in signedFold. Bound the actual advice
fold by the number of contributing submasks rather than ambient width. -/
theorem signedFold_abs_le_weight (s : Mask) (f : Mask → Int) (B : Nat)
    (h : ∀ u, (f u).natAbs ≤ B) :
    (signedFold s f).natAbs ≤ 2^weight s * B := by
  induction s generalizing f with
  | nil => simpa [signedFold,weight] using h []
  | cons b s ih =>
    have h₀ := ih (fun u => f (false::u)) (fun u => h (false::u))
    have h₁ := ih (fun u => f (true::u)) (fun u => h (true::u))
    cases b
    · simpa [signedFold,weight] using h₀
    · have ht := Int.natAbs_add_le (signedFold s (fun u => f (false::u)))
          (-(signedFold s (fun u => f (true::u))))
      rw [← Int.sub_eq_add_neg, Int.natAbs_neg] at ht
      simp only [signedFold,weight,ite_true, Nat.add_comm 1 (weight s),Nat.pow_succ,
        Nat.mul_comm (2^weight s) 2]
      rw [Nat.mul_assoc, Nat.two_mul]
      omega

theorem signedFold_abs_le (s : Mask) (f : Mask → Int) (B : Nat)
    (h : ∀ u, (f u).natAbs ≤ B) :
    (signedFold s f).natAbs ≤ 2^s.length * B :=
  Nat.le_trans (signedFold_abs_le_weight s f B h)
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) (GIR.Linear.weight_le_width s)))

theorem retrievalCoefficient_abs_le (s t : Mask) (d : Nat) :
    (GIR.Linear.coefficient s t d).natAbs ≤ 2^s.length :=
  GIR.Linear.coefficient_abs_le_width s t d

theorem lookup_abs_le (ks : List Mask) (vs : List Int) (u : Mask) (B : Nat)
    (h : ∀ v ∈ vs, v.natAbs ≤ B) :
    (lookup ks vs u).natAbs ≤ B := by
  induction ks generalizing vs with
  | nil => simp [lookup]
  | cons k ks ih =>
    cases vs with
    | nil => simp [lookup]
    | cons v vs =>
      by_cases he : k = u
      · simpa [lookup,he] using h v (by simp)
      · simpa [lookup,he] using ih vs (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem retrievalConstant_abs_le_weight (s : Mask) (d : Nat) (ks : List Mask)
    (vs : List Int) (B : Nat) (h : ∀ v ∈ vs, v.natAbs ≤ B) :
    (GIR.Linear.constant s d (lookup ks vs)).natAbs ≤ 2^weight s * B := by
  unfold GIR.Linear.constant
  apply signedFold_abs_le_weight
  intro u
  split
  · exact lookup_abs_le ks vs u B h
  · simp

theorem retrievalConstant_abs_le (s : Mask) (d : Nat) (ks : List Mask)
    (vs : List Int) (B : Nat) (h : ∀ v ∈ vs, v.natAbs ≤ B) :
    (GIR.Linear.constant s d (lookup ks vs)).natAbs ≤ 2^s.length * B := by
  unfold GIR.Linear.constant
  apply signedFold_abs_le
  intro u
  split
  · exact lookup_abs_le ks vs u B h
  · simp

/-- Each actual prepared nonzero term has coefficient at most 2^maskWidth.
The term-origin theorem identifies the exact emitted coefficient. -/
theorem prepare_term_abs_le (p : GIR.Geography.Placement) (d : Nat)
    (f : GIR.CNF.Formula) (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (t : LinearTerm) (ht : t ∈ i.terms) :
    t.coefficient.natAbs ≤ 2^i.mask.length := by
  obtain ⟨b,hb,s,hs,v,hv,hedge,hmask,hvar,hc,hn,hd⟩ :=
    prepared_term_origin p d f i hi t ht
  rw [hc,hmask]
  exact retrievalCoefficient_abs_le _ _ _

/-- The actual retained term uses the allocation mask's weight. -/
theorem prepare_term_abs_le_weight (p : GIR.Geography.Placement) (d : Nat)
    (f : GIR.CNF.Formula) (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (t : LinearTerm) (ht : t ∈ i.terms) :
    t.coefficient.natAbs ≤ 2^(weight i.mask-1) := by
  obtain ⟨b,hb,s,hs,v,hv,hedge,hmask,hvar,hc,hn,hd⟩ :=
    prepared_term_origin p d f i hi t ht
  rw [hc,hmask]
  exact GIR.Linear.coefficient_abs_le_weight _ _ _

/-- An explicit concrete bound with the actual term count and advice row.
The domain-enumeration proof must subsequently bound every entry of that row. -/
theorem prepare_linear_mass (p : GIR.Geography.Placement) (d : Nat)
    (f : GIR.CNF.Formula) (eta : Hints) (i : Incidence)
    (hi : i ∈ (prepare p d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (B : Nat)
    (h : ∀ z ∈ eta[i.copy]!, z.natAbs ≤ B) :
    coefficientMass (schemeLinearPart (preparedView (prepare p d f))
      eta axis remote i x) ≤ 2^i.mask.length * (B+i.terms.length) := by
  have ha := retrievalConstant_abs_le i.mask d (prepare p d f).keys eta[i.copy]! B h
  have ht := schemeLinearPart_mass_uniform (preparedView (prepare p d f)) eta
    axis remote i x (2^i.mask.length*B) i.terms.length (2^i.mask.length)
    ha (by exact Nat.le_refl _) (fun t ht => prepare_term_abs_le p d f i hi t ht)
  calc
    _ ≤ 2^i.mask.length*B + i.terms.length*2^i.mask.length := ht
    _ = _ := by rw [Nat.mul_add, Nat.mul_comm i.terms.length]

/-- Keep the advice constant and signed retrieval terms separate. The
former has at most 2^weight contributing leaves; the latter use the
closed-form 2^(weight-1) envelope. No validity premise on the advice
row is needed beyond its entry bound. -/
theorem prepare_linear_mass_weight (p : GIR.Geography.Placement) (d : Nat)
    (f : GIR.CNF.Formula) (eta : Hints) (i : Incidence)
    (hi : i ∈ (prepare p d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (B : Nat)
    (h : ∀ z ∈ eta[i.copy]!, z.natAbs ≤ B) :
    coefficientMass (schemeLinearPart (preparedView (prepare p d f))
      eta axis remote i x) ≤ 2^weight i.mask*B + i.terms.length*2^(weight i.mask-1) := by
  have ha := retrievalConstant_abs_le_weight i.mask d (prepare p d f).keys eta[i.copy]! B h
  exact schemeLinearPart_mass_uniform (preparedView (prepare p d f)) eta
    axis remote i x (2^weight i.mask*B) i.terms.length (2^(weight i.mask-1))
    ha (Nat.le_refl _) (fun t ht => prepare_term_abs_le_weight p d f i hi t ht)

/-- Uniform specialization for an occupied block of capacity at most
2^(2*k). This exponent is one k smaller than the ambient-width estimate. -/
theorem weighted_linear_budget (k B T : Nat) (hB : B ≤ 2^(2*k)) (hT : T ≤ 2^(2*k)) :
    2^k*B + T*2^(k-1) ≤ 2^(3*k+1) := by
  have hpow : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  calc
    _ ≤ 2^k*2^(2*k) + 2^(2*k)*2^k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hB) (Nat.mul_le_mul hT hpow)
    _ = _ := by
      rw [Nat.mul_comm (2^(2*k)) (2^k), ← Nat.mul_two, ← Nat.pow_add, ← Nat.pow_succ]
      congr 1
      omega

#print axioms signedFold_abs_le_weight
#print axioms retrievalConstant_abs_le_weight
#print axioms prepare_linear_mass_weight
#print axioms weighted_linear_budget
#print axioms signedFold_abs_le
#print axioms retrievalCoefficient_abs_le
#print axioms lookup_abs_le
#print axioms retrievalConstant_abs_le
#print axioms prepare_term_abs_le
#print axioms prepare_term_abs_le_weight
#print axioms prepare_linear_mass
end GIR.Complexity
