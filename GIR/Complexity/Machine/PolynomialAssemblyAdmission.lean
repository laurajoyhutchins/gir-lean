import GIR.Complexity.Machine.PolynomialAssemblyCollector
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

#print axioms product_prefix_admission
#print axioms sum_prefix_admission
end GIR.Complexity.PolynomialAssembly.Fold
