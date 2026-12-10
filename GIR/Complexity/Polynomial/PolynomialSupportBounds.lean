import GIR.Algebra.PolynomialSupportCore
import GIR.Scheme.Definition

/-! Degree propagation through the physical sparse lists used by GIR.
The factor-fold invariant is stated with a running degree budget, so it
also applies to intermediate accumulators and not just the final output. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Scheme

theorem scalar_support (u D : Nat) (z : Int) :
    KeysWithin (BoundedKey u D) (scalar u z) := by
  unfold scalar
  apply keysWithin_insert
  · constructor
    · simp
    · intro i hi
      have h : i = 0 := (List.mem_replicate.mp hi).2
      omega
  · simp [KeysWithin, keys]

theorem scalar_keys_nodup (u : Nat) (z : Int) :
    (keys (scalar u z)).Nodup := by
  unfold scalar
  exact keys_insert_nodup _ _ [] (by simp [keys])

theorem neg_support (P : Exponent → Prop) (p : Poly)
    (h : KeysWithin P p) : KeysWithin P (neg p) := by
  intro e he
  apply h e
  simpa [keys,neg,List.map_map,Function.comp_def] using he

theorem productFold_support (u D A : Nat) (ps : List Poly) (acc : Poly)
    (ha : KeysWithin (BoundedKey u A) acc)
    (hp : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p) :
    KeysWithin (BoundedKey u (A+ps.length*D)) (ps.foldl mul acc) := by
  induction ps generalizing A acc with
  | nil => simpa using ha
  | cons p ps ih =>
    have hm := keysWithin_mul_bounded u A D acc p ha (hp p (by simp))
    have ht := ih (A+D) (mul acc p) hm
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simpa [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem product_support (u D : Nat) (ps : List Poly)
    (h : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p) :
    KeysWithin (BoundedKey u (ps.length*D)) (product u ps) := by
  simpa [product] using productFold_support u D 0 ps (scalar u 1)
    (scalar_support u 0 1) h

theorem product_keys_nodup (u : Nat) (ps : List Poly) :
    (keys (product u ps)).Nodup := by
  unfold product
  apply GIR.Algebra.foldl_preserves mul (fun p => (keys p).Nodup) ps (scalar u 1)
    (scalar_keys_nodup u 1)
  intro p _ a _
  exact keys_mul_nodup a p

theorem product_support_length_le (u D : Nat) (ps : List Poly)
    (h : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p) :
    (product u ps).length ≤ (ps.length*D+1)^u :=
  bounded_support_length_core _ _ _ (product_keys_nodup u ps) (product_support u D ps h)

/-- The actual decoder only inserts emitted term keys or the scalar zero
key. The support premise is about the actual term list, not its evaluation
at the all-one point. -/
theorem schemeLinearPart_support (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) (D : Nat)
    (h : ∀ t ∈ s.terms i, BoundedKey s.width D t.degree) :
    KeysWithin (BoundedKey s.width D)
      (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearPart
  dsimp only
  apply GIR.Algebra.foldl_preserves _ (KeysWithin (BoundedKey s.width D))
    (s.terms i) _ (scalar_support s.width D _)
  intro t ht a ha
  split
  · exact keysWithin_insert _ _ _ _ (h t ht) ha
  · exact ha

theorem schemeLinearPart_keys_nodup (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) :
    (keys (schemeLinearPart s eta axis remote i x)).Nodup := by
  unfold schemeLinearPart
  dsimp only
  apply GIR.Algebra.foldl_preserves _ (fun a => (keys a).Nodup)
    (s.terms i) _ (scalar_keys_nodup s.width _)
  intro t _ a ha
  split
  · exact keys_insert_nodup _ _ _ ha
  · exact ha

#print axioms scalar_support
#print axioms scalar_keys_nodup
#print axioms neg_support
#print axioms productFold_support
#print axioms product_support
#print axioms product_keys_nodup
#print axioms product_support_length_le
#print axioms schemeLinearPart_support
#print axioms schemeLinearPart_keys_nodup
end GIR.Complexity
