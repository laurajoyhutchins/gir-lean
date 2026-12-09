import GIR.Algebra.PolynomialSupportCore

/-! Exact sparse representation normalization. Nonzero coefficients and
distinct keys, rather than coefficient equality alone, justify removal of
the empty-accumulator insertion pass. -/
namespace GIR.Algebra

def NonzeroTerms (p : Poly) : Prop := ∀ t ∈ p, t.2 ≠ 0

theorem insertTerm_nonzero (e : Exponent) (c : Int) (p : Poly)
    (hp : NonzeroTerms p) : NonzeroTerms (insertTerm e c p) := by
  induction p with
  | nil =>
    by_cases h : c = 0 <;> simp [insertTerm,NonzeroTerms,h]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    have htail : NonzeroTerms p := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hv : v ≠ 0 := hp (f,v) (by simp)
    by_cases h : e = f
    · subst f
      by_cases hc : c+v = 0
      · simpa [insertTerm,hc] using htail
      · have he : insertTerm e c ((e,v)::p) = (e,c+v)::p := by simp [insertTerm,hc]
        rw [he]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact htail t ht
    · rw [show insertTerm e c ((f,v)::p) = (f,v)::insertTerm e c p by simp [insertTerm,h]]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hv
      · exact ih htail t ht

theorem add_nonzero (p q : Poly) (hp : NonzeroTerms p) : NonzeroTerms (add p q) := by
  unfold add
  apply foldl_preserves _ NonzeroTerms q p hp
  intro t _ a ha
  exact insertTerm_nonzero _ _ _ ha

theorem mul_nonzero (p q : Poly) : NonzeroTerms (mul p q) := by
  unfold mul
  apply foldl_preserves _ NonzeroTerms p [] (by simp [NonzeroTerms])
  intro t _ a ha
  rcases t with ⟨e,c⟩
  apply foldl_preserves _ NonzeroTerms q a ha
  intro u _ b hb
  exact insertTerm_nonzero _ _ _ hb

theorem product_nonzero (u : Nat) (ps : List Poly) : NonzeroTerms (product u ps) := by
  unfold product
  apply foldl_preserves mul NonzeroTerms ps _
  · exact insertTerm_nonzero _ _ [] (by simp [NonzeroTerms])
  · intro p _ a _; exact mul_nonzero a p

theorem neg_nonzero (p : Poly) (h : NonzeroTerms p) : NonzeroTerms (neg p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  rcases u with ⟨e,c⟩
  simpa using h (e,c) hu

private theorem add_cons_of_absent (t : Exponent × Int) (p q : Poly)
    (h : t.1 ∉ keys q) : add (t::p) q = t::add p q := by
  induction q generalizing p with
  | nil => rfl
  | cons u q ih =>
    rcases t with ⟨e,c⟩
    rcases u with ⟨f,v⟩
    have hn : f ≠ e := by
      intro he; apply h; simp [keys,he]
    have ht : e ∉ keys q := by
      intro he; apply h; exact List.mem_cons_of_mem _ he
    change add (insertTerm f v ((e,c)::p)) q = (e,c)::add (insertTerm f v p) q
    rw [show insertTerm f v ((e,c)::p) = (e,c)::insertTerm f v p by simp [insertTerm,hn]]
    exact ih _ ht

theorem add_empty_of_canonical (p : Poly) (hn : (keys p).Nodup)
    (hz : NonzeroTerms p) : add [] p = p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    have hc : c ≠ 0 := hz (e,c) (by simp)
    have htail : NonzeroTerms p := fun t ht => hz t (List.mem_cons_of_mem _ ht)
    obtain ⟨he,hn'⟩ := List.nodup_cons.mp hn
    change add (insertTerm e c []) p = (e,c)::p
    rw [show insertTerm e c [] = [(e,c)] by simp [insertTerm,hc]]
    rw [add_cons_of_absent _ [] p he,ih hn' htail]

theorem add_empty_neg_product (W : Nat) (ps : List Poly) :
    add [] (neg (product W ps)) = neg (product W ps) := by
  apply add_empty_of_canonical
  · unfold keys neg
    simp only [List.map_map,Function.comp_def]
    unfold product
    apply foldl_preserves mul (fun p => (keys p).Nodup) ps _
    · simp [keys,scalar,insertTerm]
    · intro p _ a _; exact keys_mul_nodup _ _
  · exact neg_nonzero _ (product_nonzero W ps)

#print axioms add_empty_of_canonical
#print axioms add_empty_neg_product
end GIR.Algebra
