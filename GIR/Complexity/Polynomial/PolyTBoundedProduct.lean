import GIR.Complexity.Polynomial.PolyTMultiplication
import GIR.Complexity.Polynomial.PolynomialSupportBounds
import GIR.Algebra.PolynomialMass

/-! Turn the existing support and coefficient-mass bounds into bounds on
the actual PolyT encoding of every product prefix. An arbitrary list of
polynomial factors is NOT asserted to have polynomial-size products. -/
namespace GIR.Complexity.PolyTBoundedProduct
open Groundwork GIR.Algebra

private theorem list_len_bound {α : Type} [Enc α] (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, len x + 2 ≤ B) :
    len xs ≤ xs.length * B + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The encoding charges binary coordinate widths, not their numerical
values. The coefficient bound is on the physical signed coefficient. -/
def encodedEnvelope (u D K B : Nat) : Nat :=
  K * (u * (3 * Nat.size D + 4) + 3 * B + 16) + 2

theorem polynomial_len_le (p : Poly) (u D K B : Nat)
    (hk : KeysWithin (BoundedKey u D) p)
    (hs : p.length ≤ K) (hm : coefficientMass p ≤ 2^B) :
    len p ≤ encodedEnvelope u D K B := by
  have hsize : Nat.size (2^B) ≤ B+1 := by
    rw [Nat.size_le, pow_succ]
    have hp : 0 < 2^B := Nat.pow_pos (by decide)
    omega
  have ht : ∀ t ∈ p, len t + 2 ≤
      u * (3 * Nat.size D + 4) + 3 * B + 16 := by
    intro t ht
    rcases t with ⟨e,z⟩
    have he : BoundedKey u D e := hk e (List.mem_map.mpr ⟨(e,z),ht,rfl⟩)
    have hcoord := list_len_bound e (3 * Nat.size D + 4) (by
      intro i hi
      have h := Nat.size_le_size (he.2 i hi)
      rw [len_nat]
      omega)
    rw [he.1] at hcoord
    have hz := (storedCoefficient_le_mass p e z ht).trans hm
    have hb := (Nat.size_le_size hz).trans hsize
    rw [len_pair, len_int]
    omega
  exact (list_len_bound p _ ht).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)

/-- Use the existing product support theorem on every actual prefix,
and the existing multiplicative coefficient-mass theorem. K is an
explicit support allowance, not an assumed output-size oracle. -/
theorem product_prefix_len (u D K B : Nat) (ps : List Poly)
    (hs : ∀ q ∈ ps, KeysWithin (BoundedKey u D) q)
    (hK : (ps.length * D + 1)^u ≤ K)
    (hm : ∀ k, (((ps.take k).map coefficientMass).prod) ≤ 2^B)
    (k : Nat) :
    len (product u (ps.take k)) ≤ encodedEnvelope u (ps.length * D) K B := by
  have hp : ∀ q ∈ ps.take k, KeysWithin (BoundedKey u D) q :=
    fun q hq => hs q (List.mem_of_mem_take hq)
  have hdeg := product_support u D (ps.take k) hp
  have hl : (ps.take k).length ≤ ps.length := List.length_take_le' _ _
  have hd := Nat.mul_le_mul_right D hl
  have hkeys : KeysWithin (BoundedKey u (ps.length*D)) (product u (ps.take k)) := by
    intro e he
    obtain ⟨hwidth,hentries⟩ := hdeg e he
    exact ⟨hwidth, fun i hi => (hentries i hi).trans hd⟩
  have hsupport := (product_support_length_le u D (ps.take k) hp).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) u).trans hK)
  exact polynomial_len_le _ _ _ _ _ hkeys hsupport
    ((coefficientMass_product u (ps.take k)).trans (hm k))

/-- Generic composition with the existing PolyT fold theorem.
The caller must certify factor generation, initialization and a
polynomial envelope in the *encoded local input size*. In particular
this theorem does not assert polynomial time in the original CNF size. -/
theorem product_poly_of_envelope {α : Type} [Enc α]
    (u D K B : α → Nat) (ps : α → List Poly)
    (hps : PolyT ps) (hinit : PolyT (fun x => scalar (u x) 1))
    (hs : ∀ x q, q ∈ ps x → KeysWithin (BoundedKey (u x) (D x)) q)
    (hk : ∀ x, ((ps x).length * D x + 1)^(u x) ≤ K x)
    (hm : ∀ x k, ((((ps x).take k).map coefficientMass).prod) ≤ 2^(B x))
    (E : Nat → Nat) (hE : PB E)
    (hbound : ∀ x, encodedEnvelope (u x) ((ps x).length * D x) (K x) (B x) ≤ E (len x)) :
    PolyT (fun x => product (u x) (ps x)) := by
  unfold product
  refine PolyT.foldl (g := fun (_ : α) (a q : Poly) => mul a q)
    hps hinit ?_ ⟨E,hE,?_⟩
  · exact PolyT.comp (g := fun p : α × Poly × Poly => (p.2.1,p.2.2))
      PolyTMultiplication.mul_poly (by fun_prop)
  · intro x k
    exact (product_prefix_len (u x) (D x) (K x) (B x) (ps x)
      (hs x) (hk x) (hm x) k).trans (hbound x)

#print axioms polynomial_len_le
#print axioms product_prefix_len
#print axioms product_poly_of_envelope
end GIR.Complexity.PolyTBoundedProduct
