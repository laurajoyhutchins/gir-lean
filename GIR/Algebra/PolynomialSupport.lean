import GIR.Algebra.PolynomialSupportCore
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace GIR.Algebra

/-- Convert a finite universe of possible keys to a bound on the physical
list, without counting repeated or cancelled monomials as extra slots. -/
theorem support_length_le (p : Poly) (keyUniverse : Finset Exponent)
    (hn : (keys p).Nodup) (h : KeysWithin (fun e => e ∈ keyUniverse) p) :
    p.length ≤ keyUniverse.card := by
  have hs : (keys p).toFinset ⊆ keyUniverse := by
    intro e he
    exact h e (by simpa using he)
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hc
  simpa [keys] using hc

/-- The explicit finite universe of width-u keys with each coordinate
at most D. Its definition is proof infrastructure, not part of counting. -/
noncomputable def boundedUniverse (u D : Nat) : Finset Exponent :=
  (Finset.univ : Finset (Fin u → Fin (D+1))).image
    (fun f => List.ofFn (fun i => (f i).val))

theorem boundedKey_mem_universe (u D : Nat) (e : Exponent)
    (h : BoundedKey u D e) : e ∈ boundedUniverse u D := by
  classical
  obtain ⟨hl,hb⟩ := h
  let f : Fin u → Fin (D+1) := fun i =>
    ⟨e[i.val]'(by omega), Nat.lt_succ_of_le (hb _ (List.getElem_mem _))⟩
  apply Finset.mem_image.mpr
  refine ⟨f, Finset.mem_univ _, ?_⟩
  apply List.ext_getElem
  · simp [hl]
  · intro j hj he
    simp [f]

theorem boundedUniverse_card_le (u D : Nat) :
    (boundedUniverse u D).card ≤ (D+1)^u := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin u → Fin (D+1))).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_fun]

theorem bounded_support_length_le (u D : Nat) (p : Poly)
    (hn : (keys p).Nodup) (hp : KeysWithin (BoundedKey u D) p) :
    p.length ≤ (D+1)^u :=
  (support_length_le p (boundedUniverse u D) hn
    (fun e he => boundedKey_mem_universe u D e (hp e he))).trans
      (boundedUniverse_card_le u D)

theorem mul_bounded_support_length_le (u D E : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p)
    (hq : KeysWithin (BoundedKey u E) q) :
    (mul p q).length ≤ (D+E+1)^u :=
  bounded_support_length_le _ _ _ (keys_mul_nodup p q)
    (keysWithin_mul_bounded u D E p q hp hq)

#print axioms boundedKey_mem_universe
#print axioms boundedUniverse_card_le
#print axioms bounded_support_length_le
#print axioms mul_bounded_support_length_le
#print axioms keys_insert_subset
#print axioms keys_insert_nodup
#print axioms keysWithin_insert
#print axioms keys_add_nodup
#print axioms keysWithin_add
#print axioms keys_mulRow_nodup
#print axioms keys_mulFold_nodup
#print axioms keys_mul_nodup
#print axioms keysWithin_mulRow
#print axioms keysWithin_mulFold
#print axioms keysWithin_mul
#print axioms boundedKey_zip
#print axioms keysWithin_mul_bounded
#print axioms support_length_le

end GIR.Algebra
