import GIR.Algebra.Polynomial
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-! Physical support invariants for the actual insert-and-merge algorithm.
The invariants apply to the stored list, not just its semantic coefficients. -/
namespace GIR.Counting

def keys (p : Poly) : List Exponent := p.map Prod.fst

def KeysWithin (P : Exponent → Prop) (p : Poly) : Prop :=
  ∀ e ∈ keys p, P e

theorem keys_insert_subset (e : Exponent) (c : Int) (p : Poly) :
    ∀ f ∈ keys (insertTerm e c p), f = e ∨ f ∈ keys p := by
  induction p with
  | nil =>
    intro f hf
    by_cases h : c = 0
    · simp [insertTerm, keys, h] at hf
    · simpa [insertTerm, keys, h] using hf
  | cons t p ih =>
    rcases t with ⟨g,v⟩
    intro f hf
    by_cases h : e = g
    · subst g
      by_cases hz : c+v = 0 <;> simp [insertTerm, keys, hz] at hf ⊢ <;> aesop
    · simp only [insertTerm, show (e == g) = false by simpa using h, Bool.false_eq_true,
        if_false, keys, List.map_cons, List.mem_cons] at hf ⊢
      rcases hf with hf | hf
      · exact Or.inr (Or.inl hf)
      · have hs := ih f hf
        exact hs.imp id Or.inr

theorem keys_insert_nodup (e : Exponent) (c : Int) (p : Poly)
    (hp : (keys p).Nodup) : (keys (insertTerm e c p)).Nodup := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm, keys, h]
  | cons t p ih =>
    rcases t with ⟨g,v⟩
    have hs : g ∉ keys p ∧ (keys p).Nodup := by
      simpa [keys] using hp
    by_cases h : e = g
    · subst g
      by_cases hz : c+v = 0
      · simpa [insertTerm, keys, hz] using hs.2
      · simpa [insertTerm, keys, hz] using hp
    · have hn : g ∉ keys (insertTerm e c p) := by
        intro hm
        rcases keys_insert_subset e c p g hm with he | he
        · exact h he.symm
        · exact hs.1 he
      have ht := ih hs.2
      simpa [insertTerm, keys, h] using
        (List.nodup_cons.mpr ⟨hn, ht⟩)

theorem keysWithin_insert (P : Exponent → Prop) (e : Exponent) (c : Int)
    (p : Poly) (he : P e) (hp : KeysWithin P p) :
    KeysWithin P (insertTerm e c p) := by
  intro f hf
  rcases keys_insert_subset e c p f hf with h | h
  · simpa [h] using he
  · exact hp f h

/-- General fold invariant: every intermediate accumulator is obtained
by the same insert operation, so both support and uniqueness persist. -/
theorem foldl_preserves (step : Poly → α → Poly) (Q : Poly → Prop)
    (xs : List α) (acc : Poly) (ha : Q acc)
    (h : ∀ x ∈ xs, ∀ a, Q a → Q (step a x)) :
    Q (xs.foldl step acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (step acc x) (h x (by simp) acc ha)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem keys_add_nodup (p q : Poly) (hp : (keys p).Nodup) :
    (keys (add p q)).Nodup := by
  unfold add
  apply foldl_preserves _ (fun a => (keys a).Nodup) q p hp
  intro t _ a ha
  exact keys_insert_nodup t.1 t.2 a ha

theorem keysWithin_add (P : Exponent → Prop) (p q : Poly)
    (hp : KeysWithin P p) (hq : KeysWithin P q) : KeysWithin P (add p q) := by
  unfold add
  apply foldl_preserves _ (KeysWithin P) q p hp
  intro t ht a ha
  exact keysWithin_insert P t.1 t.2 a (hq _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) ha

theorem keys_mulRow_nodup (e : Exponent) (c : Int) (q acc : Poly)
    (ha : (keys acc).Nodup) :
    (keys (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc)).Nodup := by
  apply foldl_preserves _ (fun a => (keys a).Nodup) q acc ha
  intro t _ a h
  exact keys_insert_nodup _ _ _ h

theorem keys_mulFold_nodup (p q acc : Poly) (ha : (keys acc).Nodup) :
    (keys (p.foldl (fun a (e,c) => q.foldl (fun b (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc)).Nodup := by
  apply foldl_preserves _ (fun a => (keys a).Nodup) p acc ha
  intro t _ a h
  exact keys_mulRow_nodup t.1 t.2 q a h

theorem keys_mul_nodup (p q : Poly) : (keys (mul p q)).Nodup :=
  keys_mulFold_nodup p q [] (by simp [keys])

theorem keysWithin_mulRow (P : Exponent → Prop) (e : Exponent) (c : Int)
    (q acc : Poly) (ha : KeysWithin P acc)
    (h : ∀ f ∈ keys q, P (List.zipWith (·+·) e f)) :
    KeysWithin P (q.foldl (fun a (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) := by
  apply foldl_preserves _ (KeysWithin P) q acc ha
  intro t ht a hacc
  exact keysWithin_insert P _ _ _ (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) hacc

theorem keysWithin_mulFold (P : Exponent → Prop) (p q acc : Poly)
    (ha : KeysWithin P acc)
    (h : ∀ e ∈ keys p, ∀ f ∈ keys q, P (List.zipWith (·+·) e f)) :
    KeysWithin P (p.foldl (fun a (e,c) => q.foldl (fun b (f,v) =>
      insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) := by
  apply foldl_preserves _ (KeysWithin P) p acc ha
  intro t ht a hacc
  exact keysWithin_mulRow P t.1 t.2 q a hacc
    (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

theorem keysWithin_mul (P : Exponent → Prop) (p q : Poly)
    (h : ∀ e ∈ keys p, ∀ f ∈ keys q, P (List.zipWith (·+·) e f)) :
    KeysWithin P (mul p q) :=
  keysWithin_mulFold P p q [] (by simp [KeysWithin,keys]) h

def BoundedKey (u D : Nat) (e : Exponent) : Prop :=
  e.length = u ∧ ∀ i ∈ e, i ≤ D

theorem boundedKey_zip (u D E : Nat) (e f : Exponent)
    (he : BoundedKey u D e) (hf : BoundedKey u E f) :
    BoundedKey u (D+E) (List.zipWith (·+·) e f) := by
  induction e generalizing f u with
  | nil =>
    have hu : u = 0 := by
      have hl := he.1
      simp at hl
      omega
    subst u
    simp [BoundedKey]
  | cons x e ih =>
    cases f with
    | nil =>
      simp [BoundedKey] at he hf
      omega
    | cons y f =>
      obtain ⟨helen, heb⟩ := he
      obtain ⟨hflen, hfb⟩ := hf
      have he' : BoundedKey e.length D e :=
        ⟨rfl, fun i hi => heb i (List.mem_cons_of_mem _ hi)⟩
      have hf' : BoundedKey e.length E f :=
        ⟨by simp at helen hflen; omega, fun i hi => hfb i (List.mem_cons_of_mem _ hi)⟩
      obtain ⟨hl,hb⟩ := ih (u := e.length) (f := f) he' hf'
      constructor
      · simp [List.zipWith, hl] at *
        omega
      · intro i hi
        simp only [List.zipWith, List.mem_cons] at hi
        rcases hi with h | h
        · subst i
          exact Nat.add_le_add (heb x (by simp)) (hfb y (by simp))
        · exact hb i h

theorem keysWithin_mul_bounded (u D E : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey u D) p)
    (hq : KeysWithin (BoundedKey u E) q) :
    KeysWithin (BoundedKey u (D+E)) (mul p q) :=
  keysWithin_mul _ p q (fun e he f hf => boundedKey_zip u D E e f (hp e he) (hq f hf))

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

end GIR.Counting
