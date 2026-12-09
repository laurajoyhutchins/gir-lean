import GIR.Complexity.Machine.PolynomialAssemblyFold
import GIR.Complexity.Machine.PolynomialAffine
import GIR.Complexity.Polynomial.ClusterCoefficientMass
import GIR.Complexity.Polynomial.PrefixPolynomialStorage
import GIR.Complexity.Polynomial.PolynomialSupportBounds

/-! Admission from the existing polynomial support and absolute mass
theorems. The product exponent bound includes every earlier factor,
even if a later factor is zero; the sum bound includes every earlier
summand before cancellation. No new arithmetic prefix induction. -/
namespace GIR.Complexity.PolynomialAssembly.Fold
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BatchVolumeArithmetic

theorem product_prefix_admission (W D A : Nat) (items : List Poly)
    (hf : ∀ p ∈ items, KeysWithin (BoundedKey W D) p ∧ coefficientMass p ≤ 2^A)
    (pre : List Poly) (q : Poly) (rest : List Poly) (hs : items = pre++q::rest) :
    let G := items.length*D
    let B := A*items.length
    admitted true (upperExponent G) W B G D B
      (pre.foldl (step true) (scalar W 1)) q := by
  let G := items.length*D
  let B := A*items.length
  have hpre (p : Poly) (hp : p ∈ pre) :=
    hf p (by rw [hs]; exact List.mem_append.mpr (Or.inl hp))
  have hq := hf q (by rw [hs]; simp)
  have hlen : pre.length+1 ≤ items.length := by
    rw [hs,List.length_append,List.length_cons]; omega
  have hdegree : pre.length*D ≤ G := Nat.mul_le_mul_right _
    (show pre.length ≤ items.length by omega)
  have hqdegree : D ≤ G := by
    have h := Nat.mul_le_mul_right D (show 1 ≤ items.length by omega)
    simpa [G] using h
  have hk := product_support W D pre (fun p hp => (hpre p hp).1)
  have hk' : KeysWithin (BoundedKey W G) (product W pre) := by
    intro e he
    obtain ⟨hw,hb⟩ := hk e he
    exact ⟨hw,fun x hx => (hb x hx).trans hdegree⟩
  have hm : coefficientMass (product W pre) ≤ 2^(A*pre.length) := by
    apply (coefficientMass_product W pre).trans
    simpa only [Nat.pow_mul] using
      (prod_le_pow pre coefficientMass (2^A) (fun p hp => (hpre p hp).2))
  have hbudget : A*pre.length+A ≤ B := by
    have h := Nat.mul_le_mul_left A hlen
    simpa [B,Nat.mul_add] using h
  have hmass : coefficientMass (product W pre)*coefficientMass q ≤ 2^B := by
    calc
      _ ≤ 2^(A*pre.length)*2^A := Nat.mul_le_mul hm hq.2
      _ = 2^(A*pre.length+A) := (Nat.pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget
  have hpm : coefficientMass (product W pre) ≤ 2^B :=
    hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hqm : coefficientMass q ≤ 2^B :=
    hq.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hq' : KeysWithin (BoundedKey W G) q := by
    intro e he
    obtain ⟨hw,hb⟩ := hq.1 e he
    exact ⟨hw,fun x hx => (hb x hx).trans hqdegree⟩
  have hi : ∀ t ∈ product W pre ++ q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^(upperExponent G)) ∧ t.2.natAbs ≤ 2^B := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have h := hk' t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact ⟨h.1,fun x hx => (h.2 x hx).trans (le_two_pow_upperExponent G),
        (storedCoefficient_le_mass _ _ _ ht).trans hpm⟩
    · have h := hq' t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact ⟨h.1,fun x hx => (h.2 x hx).trans (le_two_pow_upperExponent G),
        (storedCoefficient_le_mass _ _ _ ht).trans hqm⟩
  simpa only [admitted,step,product,if_true] using
    (show KeysWithin (BoundedKey W G) (product W pre) ∧
      KeysWithin (BoundedKey W D) q ∧
      coefficientMass (product W pre)*coefficientMass q ≤ 2^B ∧
      (∀ t ∈ product W pre++q, t.1.length = W ∧
        (∀ x ∈ t.1, x ≤ 2^(upperExponent G)) ∧ t.2.natAbs ≤ 2^B)
      from ⟨hk',hq.1,hmass,hi⟩)

theorem sum_prefix_admission (W D M B : Nat) (items : List Poly)
    (hf : ∀ p ∈ items, KeysWithin (BoundedKey W D) p ∧ coefficientMass p ≤ M)
    (hm : items.length*M ≤ 2^B)
    (pre : List Poly) (q : Poly) (rest : List Poly) (hs : items = pre++q::rest) :
    admitted false (upperExponent D) W B D D B (pre.foldl (step false) []) q := by
  have hpre (p : Poly) (hp : p ∈ pre) :=
    hf p (by rw [hs]; exact List.mem_append.mpr (Or.inl hp))
  have hq := hf q (by rw [hs]; simp)
  have hk : KeysWithin (BoundedKey W D) (pre.foldl add []) ∧
      (keys (pre.foldl add [])).Nodup := by
    apply foldl_preserves add (fun p => KeysWithin (BoundedKey W D) p ∧ (keys p).Nodup)
    · simp [KeysWithin,keys]
    · intro p hp a ha
      exact ⟨keysWithin_add _ _ _ ha.1 (hpre p hp).1,keys_add_nodup _ _ ha.2⟩
  have hmass := PrefixPolynomialStorage.sumFold_mass
    (fun p : Poly => some p) pre [] M (by
      intro x hx p he
      have h := Option.some.inj he
      subst p
      exact (hpre x hx).2)
  have hmass' : coefficientMass (pre.foldl add []) ≤ pre.length*M := by
    simpa [coefficientMass] using hmass
  have hlen : pre.length+1 ≤ items.length := by
    rw [hs,List.length_append,List.length_cons]; omega
  have htotal : coefficientMass (pre.foldl add [])+coefficientMass q ≤ 2^B := by
    calc
      _ ≤ pre.length*M+M := Nat.add_le_add hmass' hq.2
      _ = (pre.length+1)*M := by simp [Nat.add_mul]
      _ ≤ items.length*M := Nat.mul_le_mul_right M hlen
      _ ≤ _ := hm
  exact ⟨hk.1,hq.1,hk.2,htotal⟩


/-- A single finite envelope for every visit, including physical movement
and cleanup. The arithmetic machines use only operand record counts
and the fixed bit-width parameters. -/
def uniformVisit (mode : Bool) (H W C D E B P Q L R : Nat) : Nat :=
  let T := if mode then 8+MeasuredPolynomialProduct.productAllowance H W C D E B P Q
    else 6+SignedAccumulationRuntime.allowance W D B Q
  3*R+6*L+10+(T+1)+55*(2*(L+R+W+T+1)+3)

theorem visitCost_le_uniform (mode : Bool) (H W C D E B P Q L R : Nat)
    (p q : Poly) (hp : p.length ≤ P) (hq : q.length ≤ Q)
    (hl : (word p).length ≤ L) (hr : (word q).length ≤ R) :
    visitCost mode H W C D E B p q ≤ uniformVisit mode H W C D E B P Q L R := by
  let T := if mode then 8+MeasuredPolynomialProduct.productAllowance H W C D E B P Q
    else 6+SignedAccumulationRuntime.allowance W D B Q
  have ht : arithmeticCost mode H W C D E B p q ≤ T := by
    cases mode
    · unfold arithmeticCost T SignedAccumulationRuntime.allowance
      simp only [Bool.false_eq_true,if_false,MeasuredPolynomialAccumulation.allowance,
        MeasuredPolynomialProduct.rowAllowance]
      gcongr
    · unfold arithmeticCost T
      simp only [if_true,MeasuredPolynomialProduct.productAllowance,
        MeasuredPolynomialProduct.rowAllowance]
      gcongr
  unfold visitCost uniformVisit
  change 3*(word q).length+6*(word p).length+10+
    (arithmeticCost mode H W C D E B p q+1)+
    55*(2*((word p).length+(word q).length+W+
      arithmeticCost mode H W C D E B p q+1)+3) ≤
    3*R+6*L+10+(T+1)+55*(2*(L+R+W+T+1)+3)
  omega

/-- Existing encoded-storage envelope, with no second physical-word
size definition maintained by the assembly module. -/
def archiveBound (W D B : Nat) : Nat :=
  1+(2*termPayload W (upperExponent D+1) (B+1)+2)*(D+1)^W

theorem word_length_le (W D B : Nat) (p : Poly)
    (hk : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hm : coefficientMass p ≤ 2^B) :
    (word p).length ≤ archiveBound W D B := by
  simpa only [word,MeasuredPolynomialFold.encodeTerm,PrefixPolynomialStorage.encodedPoly,
    List.map_map,Function.comp_def,archiveBound] using
    PrefixPolynomialStorage.encodedPoly_length_le W D B p hk hn hm

/-- Product visit bound uses the support and mass of the actual prefix,
not of the final product. This also covers a later zero factor. -/
theorem product_prefix_uniform (W D A : Nat) (items : List Poly)
    (hf : ∀ p ∈ items, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A)
    (pre : List Poly) (q : Poly) (rest : List Poly) (hs : items = pre++q::rest) :
    let G := items.length*D
    let B := A*items.length
    let H := upperExponent G
    let U := uniformVisit true H W B G D B ((G+1)^W) ((D+1)^W)
      (archiveBound W G B) (archiveBound W D A)
    admitted true H W B G D B (pre.foldl (step true) (scalar W 1)) q ∧
      visitCost true H W B G D B (pre.foldl (step true) (scalar W 1)) q ≤ U := by
  let G := items.length*D
  let B := A*items.length
  have ha := product_prefix_admission W D A items
    (fun p hp => ⟨(hf p hp).1,(hf p hp).2.2⟩) pre q rest hs
  change admitted true (upperExponent G) W B G D B (product W pre) q at ha
  have hq := hf q (by rw [hs]; simp)
  have hpn := product_keys_nodup W pre
  have hpre (p : Poly) (hp : p ∈ pre) : coefficientMass p ≤ 2^A :=
    (hf p (by rw [hs]; exact List.mem_append.mpr (Or.inl hp))).2.2
  have hm : coefficientMass (product W pre) ≤ 2^B := by
    have h := (coefficientMass_product W pre).trans
      (prod_le_pow pre coefficientMass (2^A) hpre)
    rw [← Nat.pow_mul] at h
    have hl : pre.length ≤ items.length := by rw [hs,List.length_append]; omega
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A hl))
  refine ⟨ha,?_⟩
  exact visitCost_le_uniform true (upperExponent G) W B G D B ((G+1)^W) ((D+1)^W)
    (archiveBound W G B) (archiveBound W D A) (product W pre) q
    (bounded_support_length_le W G _ hpn ha.1)
    (bounded_support_length_le W D _ hq.2.1 hq.1)
    (word_length_le W G B _ ha.1 hpn hm)
    (word_length_le W D A q hq.1 hq.2.1 hq.2.2)

/-- Uniform resource admission for an ordered signed sum. The mass
bound applies before cancellation, and the support and encoded lengths
are derived from the same envelope used for products. -/
theorem sum_prefix_uniform (W D A B : Nat) (items : List Poly)
    (hf : ∀ p ∈ items, KeysWithin (BoundedKey W D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^A)
    (hm : items.length * 2^A ≤ 2^B)
    (pre : List Poly) (q : Poly) (rest : List Poly) (hs : items = pre++q::rest) :
    let H := upperExponent D
    let U := uniformVisit false H W B D D B ((D+1)^W) ((D+1)^W)
      (archiveBound W D B) (archiveBound W D A)
    admitted false H W B D D B (pre.foldl (step false) []) q ∧
      visitCost false H W B D D B (pre.foldl (step false) []) q ≤ U := by
  let p := pre.foldl (step false) []
  have ha := sum_prefix_admission W D (2^A) B items
    (fun q hq => ⟨(hf q hq).1,(hf q hq).2.2⟩) hm pre q rest hs
  have hq := hf q (by rw [hs]; simp)
  change KeysWithin (BoundedKey W D) p ∧ KeysWithin (BoundedKey W D) q ∧
    (keys p).Nodup ∧ coefficientMass p+coefficientMass q ≤ 2^B at ha
  have hp : coefficientMass p ≤ 2^B := by omega
  refine ⟨ha,?_⟩
  exact visitCost_le_uniform false (upperExponent D) W B D D B
    ((D+1)^W) ((D+1)^W) (archiveBound W D B) (archiveBound W D A) p q
    (bounded_support_length_le W D p ha.2.2.1 ha.1)
    (bounded_support_length_le W D q hq.2.1 hq.1)
    (word_length_le W D B p ha.1 ha.2.2.1 hp)
    (word_length_le W D A q hq.1 hq.2.1 hq.2.2)

/-- A single envelope for the output of a finalized clause. Both
selection branches preserve the same support bound; adding a unit
costs at most one extra coefficient-mass bit. -/
theorem clause_output_admission (W D A : Nat) (selected : Bool) (items : List Poly)
    (hf : ∀ p ∈ items, KeysWithin (BoundedKey W D) p ∧ coefficientMass p ≤ 2^A) :
    let G := items.length*D
    let B := A*items.length+1
    let q := PolynomialAssembly.clauseValue W selected items
    KeysWithin (BoundedKey W G) q ∧ (keys q).Nodup ∧ coefficientMass q ≤ 2^B := by
  let G := items.length*D
  let B := A*items.length
  let p := product W items
  have hk : KeysWithin (BoundedKey W G) p := product_support W D items (fun q hq => (hf q hq).1)
  have hn : (keys p).Nodup := product_keys_nodup W items
  have hmass : coefficientMass p ≤ 2^B := by
    apply (coefficientMass_product W items).trans
    simpa only [B,Nat.pow_mul] using
      (prod_le_pow items coefficientMass (2^A) (fun q hq => (hf q hq).2))
  have hneg : (keys (neg p)).Nodup := by
    simpa [keys,neg,List.map_map,Function.comp_def] using hn
  have hpos : 0 < (2:Nat)^B := by positivity
  cases selected
  · change KeysWithin (BoundedKey W G) (add (scalar W 1) (neg p)) ∧
      (keys (add (scalar W 1) (neg p))).Nodup ∧
      coefficientMass (add (scalar W 1) (neg p)) ≤ 2^(B+1)
    refine ⟨keysWithin_add _ _ _ (scalar_support W G 1) (neg_support _ _ hk),
      keys_add_nodup _ _ (scalar_keys_nodup W 1),?_⟩
    have h := coefficientMass_add (scalar W 1) (neg p)
    rw [coefficientMass_scalar,coefficientMass_neg] at h
    norm_num at h
    rw [Nat.pow_succ]
    omega
  · change KeysWithin (BoundedKey W G) (neg p) ∧ (keys (neg p)).Nodup ∧
      coefficientMass (neg p) ≤ 2^(B+1)
    refine ⟨neg_support _ _ hk,hneg,?_⟩
    rw [coefficientMass_neg,Nat.pow_succ]
    omega

#print axioms sum_prefix_uniform
#print axioms clause_output_admission

#print axioms visitCost_le_uniform
#print axioms product_prefix_uniform

#print axioms product_prefix_admission
#print axioms sum_prefix_admission
end GIR.Complexity.PolynomialAssembly.Fold
