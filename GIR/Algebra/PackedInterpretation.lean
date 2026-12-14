import GIR.Algebra.PackedBinary
import GIR.Algebra.OwnershipInterpretation

/-! Guarded multiplication as a replacement primitive for the common marked
algebra. Between products retain the sparse quotient keys, selecting the
coefficient base from the actual input masses, not a guessed global bound. -/
namespace GIR.Algebra.PackedInteger
open OwnershipQuotient (project combine project_idem)

private theorem key_rank_lt (c a : Nat) (e : Exponent) (he : QuotientKey c a e) :
    rank (guardRadix c) (a+1) e < guardCells c a := by
  induction a generalizing e with
  | zero =>
    cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds =>
      cases ds with
      | nil => simpa [QuotientKey, rank, guardCells, cells] using Nat.lt_succ_of_le he
      | cons x xs => simp [QuotientKey] at he
  | succ a ih =>
    cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds =>
      have hd : d < guardRadix c := by
        change d ≤ c+1 ∧ QuotientKey c a ds at he
        unfold guardRadix
        omega
      have ht := ih ds he.2
      have hm := Nat.mul_le_mul_left (guardRadix c) (Nat.succ_le_of_lt ht)
      simp only [Nat.mul_succ] at hm
      change d + guardRadix c * rank (guardRadix c) (a+1) ds < _
      have hcells : guardCells c (a+1) = guardRadix c * guardCells c a := by
        unfold guardCells cells
        rw [Nat.pow_succ]; ac_rfl
      rw [hcells]
      omega

private theorem key_prefix (c a : Nat) (e : Exponent) (he : QuotientKey c a e) :
    GuardPrefix (guardRadix c) a e := by
  induction a generalizing e with
  | zero => cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds => cases ds with
      | nil => trivial
      | cons x xs => simp [QuotientKey] at he
  | succ a ih => cases e with
    | nil => simp [QuotientKey] at he
    | cons d ds =>
      change d ≤ c+1 ∧ QuotientKey c a ds at he
      exact ⟨by unfold guardRadix; omega, ih ds he.2⟩

private theorem key_unrank (c a : Nat) (e : Exponent) (he : QuotientKey c a e) :
    unrank (guardRadix c) a (rank (guardRadix c) (a+1) e) = e :=
  unrank_rank _ _ _ (by unfold guardRadix; omega) (key_prefix c a e he)

private theorem projected_keys (c a : Nat) (p : Poly) :
    ∀ t ∈ projectKeys c a p, QuotientKey c a t.1 := by
  intro t ht
  exact project_key c a t.1 t.1 (projectKeys_support c a p t ht)

private theorem indicator_read (j k : Nat) (ds : List Int) :
    weightedDigits (fun i => if i=k then 1 else 0) j ds =
      if j ≤ k then ds[k-j]?.getD 0 else 0 := by
  induction ds generalizing j with
  | nil => simp [weightedDigits]
  | cons d ds ih =>
    rw [weightedDigits, ih]
    by_cases h : j=k
    · subst k; simp [show ¬j+1 ≤ j by omega]
    · by_cases h' : j < k
      · have he : k-j = (k-(j+1))+1 := by omega
        simp [h, show j+1 ≤ k by omega, show j ≤ k by omega, he]
      · simp [h, show ¬j+1 ≤ k by omega, show ¬j ≤ k by omega]

private theorem guardFold_reference (c a : Nat) (p q : Poly)
    (hp : ∀ t ∈ p, QuotientKey c a t.1) (hq : ∀ t ∈ q, QuotientKey c a t.1) :
    (guardFold c a (coefficients (guardCells c a) (rankProduct (rankKeys c a p) (rankKeys c a q)))).toList =
      coefficients (guardCells c a) (quotientProductTerms c a p q) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkg : k < guardCells c a := by simpa using hk'
    rw [Array.getElem_toList]
    have h₁ := guardFold_read c a (coefficients (guardCells c a) (rankProduct (rankKeys c a p) (rankKeys c a q))) k hkg
    rw [weightedDigits_coefficients, rankedObserve_guard, quotient_product_observe c a k p q hp hq] at h₁
    have h₂ := weightedDigits_coefficients (fun i => if i=k then 1 else 0) (guardCells c a) (quotientProductTerms c a p q)
    rw [indicator_read] at h₂
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, List.getElem?_eq_getElem hk', Option.getD_some] at h₂
    rw [h₂]
    unfold guardRead at h₁
    rw [Array.getElem?_eq_getElem (by simpa using hkg), Option.getD_some] at h₁
    rw [h₁]
    unfold rankedObserve
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rcases t with ⟨i,v⟩
    by_cases h : i=k <;> simp [h,hkg]

/-- Only nonzero coefficients are retained between products. -/
def digitsPoly (c a : Nat) : Nat → List Int → Poly
  | _, [] => []
  | j, d::ds =>
    let rest := digitsPoly c a (j+1) ds
    if d=0 then rest else (unrank (guardRadix c) a j,d)::rest

private theorem digitsPoly_observe (c a : Nat) (w : Exponent → Int) (j : Nat) (ds : List Int) :
    observe w (digitsPoly c a j ds) =
      weightedDigits (fun i => w (unrank (guardRadix c) a i)) j ds := by
  induction ds generalizing j with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d=0
    · simp [digitsPoly,hd,weightedDigits,ih]
    · change observe w (if d=0 then digitsPoly c a (j+1) ds else _ :: _) = _
      rw [ite_eq_right hd]
      change d*w (unrank (guardRadix c) a j) + observe w (digitsPoly c a (j+1) ds) = _
      rw [ih, weightedDigits]

private theorem rankedObserve_append (w : Nat → Int) (n : Nat) (xs ys : RankedTerms) :
    rankedObserve w n (xs++ys) = rankedObserve w n xs + rankedObserve w n ys := by
  simp [rankedObserve, List.sum_append]

private theorem quotientRow_observe (c a : Nat) (w : Exponent → Int) (e : Exponent) (v : Int) (q : Poly) :
    rankedObserve (fun i => liftWeight c a w (unrank (guardRadix c) a i))
      (guardCells c a) (quotientProductTerms c a [(e,v)] q) =
      v*observe (fun f => liftWeight c a w (List.zipWith (·+·) e f)) q := by
  induction q with
  | nil => simp [quotientProductTerms, rankedObserve, observe]
  | cons u q ih =>
    rcases u with ⟨f,z⟩
    cases hc : combine c a e f with
    | none =>
      have hp : project c a (List.zipWith (·+·) e f) = none := hc
      simp only [quotientProductTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filterMap_cons, hc, Option.map_none] at ih ⊢
      change rankedObserve _ _ _ = v*(z*liftWeight c a w (List.zipWith (·+·) e f) + _)
      rw [ih]; simp only [liftWeight, hp, Int.mul_zero, Int.zero_add]
      rfl
    | some k =>
      have hp : project c a (List.zipWith (·+·) e f) = some k := hc
      have hk := project_key c a _ k hp
      have hi := key_rank_lt c a k hk
      have hu := key_unrank c a k hk
      have hj := project_idem c a _ k hp
      simp only [quotientProductTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filterMap_cons, hc, Option.map_some] at ih ⊢
      have hcons : ∀ (weight : Nat → Int) (n : Nat) (t : Nat × Int) (ts : RankedTerms),
          rankedObserve weight n (t::ts) = (if t.1<n then t.2*weight t.1 else 0) + rankedObserve weight n ts := by
        intros; simp only [rankedObserve, List.map_cons, List.sum_cons]
      rw [hcons]
      change (if rank (guardRadix c) (a+1) k < guardCells c a then (v*z)*liftWeight c a w (unrank (guardRadix c) a (rank (guardRadix c) (a+1) k)) else 0) + rankedObserve _ _ _ = v*(z*liftWeight c a w (List.zipWith (·+·) e f) + _)
      rw [ite_eq_left hi,hu,ih,Int.mul_add,Int.mul_assoc]
      simp only [liftWeight,hp,hj]
      rfl

private theorem quotientTerms_observe (c a : Nat) (w : Exponent → Int) (p q : Poly) :
    rankedObserve (fun i => liftWeight c a w (unrank (guardRadix c) a i))
      (guardCells c a) (quotientProductTerms c a p q) =
      observe (liftWeight c a w) (mul p q) := by
  rw [observe_mul]
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,v⟩
    have he : quotientProductTerms c a ((e,v)::p) q = quotientProductTerms c a [(e,v)] q ++ quotientProductTerms c a p q := by
      simp [quotientProductTerms]
    rw [he,rankedObserve_append,quotientRow_observe,ih]
    rfl

/-- One guarded integer product, a binary decode and a single scatter.
No polynomial pair traversal occurs in the executable implementation. -/
def packedQuotientMul (c a : Nat) (p q : Poly) : Poly :=
  let xs := rankKeys c a (projectKeys c a p)
  let ys := rankKeys c a (projectKeys c a q)
  let b := massBits (mass xs * mass ys)
  let B : Int := 2*2^b
  digitsPoly c a 0 (guardFold c a
    (binaryUnpack b (guardCells c a) (encodeTerms B xs * encodeTerms B ys))).toList

/-- All projected linear observations agree, even for malformed widths,
repeated keys and signed cancellation in the original inputs. -/
theorem packedQuotientMul_correct (c a : Nat) (p q : Poly) :
    OwnerEq c a (packedQuotientMul c a p q) (mul p q) := by
  intro w
  let P := projectKeys c a p
  let Q := projectKeys c a q
  let xs := rankKeys c a P
  let ys := rankKeys c a Q
  let b := massBits (mass xs * mass ys)
  have hb : (mass xs * mass ys : Nat) < (2:Int)^b := by
    exact_mod_cast massBits_bound (mass xs * mass ys)
  change observe (liftWeight c a w) (digitsPoly c a 0 (guardFold c a
    (binaryUnpack b (guardCells c a) (encodeTerms (2*2^b) xs * encodeTerms (2*2^b) ys))).toList) = _
  rw [digitsPoly_observe, binaryUnpack_eq]
  change weightedDigits _ 0 (guardFold c a (packedProduct (2^b) (guardCells c a)
    (encodeTerms (2*2^b) xs) (encodeTerms (2*2^b) ys))).toList = _
  rw [packedProduct_eq _ _ _ _ (by omega)]
  · change weightedDigits _ 0 (guardFold c a (coefficients (guardCells c a) (rankProduct (rankKeys c a P) (rankKeys c a Q)))).toList = _
    rw [guardFold_reference c a P Q (projected_keys c a p) (projected_keys c a q), weightedDigits_coefficients, quotientTerms_observe]
    exact ownerEq_mul (projectKeys_ownerEq c a p) (projectKeys_ownerEq c a q) w
  · intro d hd
    have hm := coefficients_bound (guardCells c a) (rankProduct xs ys) d hd
    rw [mass_product] at hm
    exact signed_bound_of_mass _ _ (by omega)

/-- The packed result and the ordinary product have exactly the same
canonical ownership projection. No equality of unprojected polynomials
or ordinary multiplication of truncated keys is asserted. -/
theorem packedQuotientMul_projection (c a : Nat) (p q : Poly) :
    ownerProjection c a (coefficientClass (packedQuotientMul c a p q)) =
      ownerProjection c a (coefficientClass p * coefficientClass q) := by
  rw [← coefficientClass_mul]
  exact (ownerEq_iff_projection c a _ _).mp (packedQuotientMul_correct c a p q)

/-- On width-admitted inputs the reference product is the existing
fixed-width semantic product, followed by ownership projection. -/
theorem packedQuotientMul_fixed (c a u : Nat) (p q : SizedPoly u) :
    ownerProjection c a (coefficientClass (packedQuotientMul c a p.val q.val)) =
      ownerProjection c a (FixedPolynomial.forget (FixedPolynomial.ofSized p * FixedPolynomial.ofSized q)) := by
  simpa only [FixedPolynomial.forget_mul, FixedPolynomial.ofSized,
    FixedPolynomial.forget_ofPoly] using packedQuotientMul_projection c a p.val q.val

/-- Reuse every existing quotient operation except multiplication. -/
def packedAlgebra (c a : Nat) : MarkedAlgebra Poly :=
  { ownerAlgebra c a with mul := packedQuotientMul c a }

/-- The original marked-polynomial semantics are preserved by the packed
backend; all common contraction proofs can be reused without duplication. -/
theorem sparse_packed_interpretation (c a : Nat) :
    Interpretation sparseAlgebra (packedAlgebra c a) (OwnerEq c a) := by
  let h := sparse_owner_interpretation c a
  refine ⟨h.zero,h.constant,h.insert,h.add,h.neg,?_⟩
  intro p q r s hp hr w
  change observe (liftWeight c a w) (mul p r) = observe (liftWeight c a w) (packedQuotientMul c a q s)
  rw [packedQuotientMul_correct c a q s w]
  exact ownerEq_mul hp hr w

#print axioms packedQuotientMul_correct
#print axioms packedQuotientMul_projection
#print axioms packedQuotientMul_fixed
#print axioms sparse_packed_interpretation
end GIR.Algebra.PackedInteger
