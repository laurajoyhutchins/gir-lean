import GIR.Complexity.Machine.CoarsePairPrefix
import GIR.Complexity.Asymptotics.CoarsePrefixArithmetic
import GIR.Complexity.Polynomial.ProductStructuralCost
import GIR.Complexity.Polynomial.ClusterCoefficientMass

/-! Resource propagation along the actual factor list. Reserve degree
and mass using the number of factors already consumed, not the final
cancelled product. These are the mathematical premises needed by the
measured multiplication loop, not a second multiplication algorithm. -/
namespace GIR.Complexity.CoarseSimulation
open GIR.Counting GIR.Algebra GIR.Scheme

theorem productFold_support (u D A : Nat) (fs : List Poly) (acc : Poly)
    (ha : KeysWithin (BoundedKey u A) acc) (hn : (keys acc).Nodup)
    (hf : ∀ p ∈ fs, KeysWithin (BoundedKey u D) p) :
    KeysWithin (BoundedKey u (A+fs.length*D)) (fs.foldl mul acc) ∧
      (keys (fs.foldl mul acc)).Nodup := by
  induction fs generalizing A acc with
  | nil => simpa using And.intro ha hn
  | cons p ps ih =>
    have h := ih (A+D) (mul acc p)
      (keysWithin_mul_bounded u A D acc p ha (hf p (by simp)))
      (keys_mul_nodup acc p) (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    have he : A+(p::ps).length*D = (A+D)+ps.length*D := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    rw [he]
    exact h

theorem product_support_prefix (u D : Nat) (fs : List Poly)
    (hf : ∀ p ∈ fs, KeysWithin (BoundedKey u D) p) :
    KeysWithin (BoundedKey u (fs.length*D)) (product u fs) ∧
      (keys (product u fs)).Nodup := by
  simpa only [product,Nat.zero_add] using
    productFold_support u D 0 fs (scalar u 1)
      (scalar_support u 0 1) (scalar_keys_nodup u 1) hf

/-- For the actual split of a factor list, the current product and the
next factor satisfy *all three* mass bounds used by the pair-prefix
bridge, even when the product has already become zero. -/
theorem factor_prefix_admission (u D b F : Nat)
    (pre rest : List Poly) (next : Poly)
    (hF : (pre++next::rest).length ≤ F)
    (hf : ∀ p ∈ pre++next::rest,
      KeysWithin (BoundedKey u D) p ∧ (keys p).Nodup ∧ coefficientMass p ≤ 2^b) :
    KeysWithin (BoundedKey u (pre.length*D)) (product u pre) ∧
      (keys (product u pre)).Nodup ∧
      KeysWithin (BoundedKey u D) next ∧ (keys next).Nodup ∧
      coefficientMass (product u pre) ≤ 2^(b*F) ∧
      coefficientMass next ≤ 2^(b*F) ∧
      coefficientMass (product u pre)*coefficientMass next ≤ 2^(b*F) := by
  have hpre : ∀ p ∈ pre, KeysWithin (BoundedKey u D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^b :=
    fun p hp => hf p (List.mem_append.mpr (Or.inl hp))
  have hnext := hf next (List.mem_append.mpr (Or.inr (by simp)))
  have hlen : pre.length+1 ≤ F := by
    simp only [List.length_append,List.length_cons] at hF
    omega
  have hmass : coefficientMass (product u pre) ≤ 2^(b*pre.length) := by
    calc
      _ ≤ (pre.map coefficientMass).prod := coefficientMass_product _ _
      _ ≤ (2^b)^pre.length := prod_le_pow pre coefficientMass _ (fun p hp => (hpre p hp).2.2)
      _ = _ := (Nat.pow_mul 2 b pre.length).symm
  have hE : b*pre.length ≤ b*F :=
    Nat.mul_le_mul_left b (by omega)
  have hB : b ≤ b*F := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ F by omega)
  have hprod : coefficientMass (product u pre)*coefficientMass next ≤ 2^(b*F) := by
    calc
      _ ≤ 2^(b*pre.length)*2^b := Nat.mul_le_mul hmass hnext.2.2
      _ = 2^(b*(pre.length+1)) := by rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hlen)
  obtain ⟨hs,hn⟩ := product_support_prefix u D pre (fun p hp => (hpre p hp).1)
  exact ⟨hs,hn,hnext.1,hnext.2.1,
    hmass.trans (Nat.pow_le_pow_right (by decide) hE),
    hnext.2.2.trans (Nat.pow_le_pow_right (by decide) hB),hprod⟩

/-- Width, coordinate bits, coefficient bits and support are the only
independent quantities needed for a common pair-resource bound. -/
theorem pairPrefixDimension_le (u D E B M : Nat)
    (hu : u ≤ M) (hH : upperExponent (D+E) ≤ M) (hB : B ≤ M)
    (hN : (D+E+1)^u ≤ M) :
    pairPrefixDimension u D E B ≤ 30*(M+1)^2 := by
  unfold pairPrefixDimension TermProductPreparation.inputWidth
  exact prefix_dimension_arithmetic _ _ _ _ _ hH hu hB hN

#print axioms productFold_support
#print axioms product_support_prefix
#print axioms factor_prefix_admission
#print axioms pairPrefixDimension_le
end GIR.Complexity.CoarseSimulation
