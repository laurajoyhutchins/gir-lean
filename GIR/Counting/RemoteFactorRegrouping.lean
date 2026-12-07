import GIR.Counting.MarkedExpansion
import GIR.Scheme.Contract

/-! Width-safe identities and exact regrouping of selected remote factors.
The operations below are the existing executable sparse polynomial operations. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval

def WidthOK (u : Nat) (p : Poly) : Prop := ∀ t ∈ p, t.1.length = u

private theorem zip_zero (e : Exponent) (u : Nat) (h : e.length = u) :
    List.zipWith (·+·) (List.replicate u 0) e = e := by
  subst u
  induction e with
  | nil => rfl
  | cons a es ih => simp [List.replicate_succ,ih]

private theorem observe_on_support (p : Poly) (f g : Exponent → Int)
    (h : ∀ t ∈ p, f t.1 = g t.1) : observe f p = observe g p := by
  unfold observe
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨e,c⟩ := t
  change c * f e = c * g e
  rw [h (e,c) ht]

theorem scalar_mul_one (u : Nat) (p : Poly) (hp : WidthOK u p) :
    PolyEq (mul (scalar u 1) p) p := by
  intro w
  rw [observe_mul,observe_scalar,Int.one_mul]
  apply observe_on_support
  intro t ht
  rw [zip_zero t.1 u (hp t ht)]

theorem scalar_mul_neg (u : Nat) (p : Poly) (hp : WidthOK u p) :
    PolyEq (mul (scalar u (-1)) p) (neg p) := by
  intro w
  rw [observe_mul,observe_scalar,observe_neg,Int.neg_mul,Int.one_mul]
  congr 1
  apply observe_on_support
  intro t ht
  rw [zip_zero t.1 u (hp t ht)]

theorem width_scalar (u : Nat) (z : Int) : WidthOK u (scalar u z) := by
  intro t ht
  by_cases hz : z = 0
  · simp [scalar,insertTerm,hz] at ht
  · simp [scalar,insertTerm,hz] at ht
    rw [ht]
    simp

def combinedFactor (p : Poly × Option Poly) : Poly :=
  match p.2 with
  | none => p.1
  | some q => mul p.1 q

private theorem mul_shuffle (a b c d : Poly) :
    PolyEq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) := by
  apply polyEq_trans (polyEq_mul_assoc a b (mul c d))
  apply polyEq_trans (polyEq_mul (polyEq_refl a) (polyEq_symm (polyEq_mul_assoc b c d)))
  apply polyEq_trans (polyEq_mul (polyEq_refl a) (polyEq_mul (polyEq_mul_comm b c) (polyEq_refl d)))
  apply polyEq_trans (polyEq_mul (polyEq_refl a) (polyEq_mul_assoc c b d))
  exact polyEq_symm (polyEq_mul_assoc a c (mul b d))

private theorem fold_mul_congr (ps : List Poly) (a b : Poly) (h : PolyEq a b) :
    PolyEq (ps.foldl mul a) (ps.foldl mul b) := by
  induction ps generalizing a b with
  | nil => exact h
  | cons p ps ih => exact ih _ _ (polyEq_mul h (polyEq_refl p))

private theorem regroupFold (ps : List (Poly × Option Poly)) (a b : Poly) :
    PolyEq ((ps.map combinedFactor).foldl mul (mul a b))
      (mul ((ps.map Prod.fst).foldl mul a) ((ps.filterMap Prod.snd).foldl mul b)) := by
  induction ps generalizing a b with
  | nil => exact polyEq_refl _
  | cons p ps ih =>
    rcases p with ⟨p,q⟩
    cases q with
    | none =>
      simp only [List.map_cons,List.foldl_cons,List.filterMap_cons,combinedFactor]
      apply polyEq_trans (fold_mul_congr _ _ _ ?_)
      · exact ih (mul a p) b
      · apply polyEq_trans (polyEq_mul_assoc a b p)
        apply polyEq_trans (polyEq_mul (polyEq_refl a) (polyEq_mul_comm b p))
        exact polyEq_symm (polyEq_mul_assoc a p b)
    | some q =>
      simp only [List.map_cons,List.foldl_cons,List.filterMap_cons,combinedFactor]
      apply polyEq_trans (fold_mul_congr _ _ _ (mul_shuffle a b p q))
      exact ih (mul a p) (mul b q)

/-- Separate one optional remote factor per occurrence without deleting
any occurrences or relying on a noncancellation hypothesis. -/
theorem regroupProduct (u : Nat) (ps : List (Poly × Option Poly)) :
    PolyEq (product u (ps.map combinedFactor))
      (mul (product u (ps.map Prod.fst)) (product u (ps.filterMap Prod.snd))) := by
  unfold product
  apply polyEq_trans (fold_mul_congr _ _ _ (polyEq_symm (scalar_mul_one u _ (width_scalar u 1))))
  exact regroupFold ps _ _

theorem width_insert (u : Nat) (e : Exponent) (c : Int) (p : Poly)
    (he : e.length = u) (hp : WidthOK u p) : WidthOK u (insertTerm e c p) := by
  induction p with
  | nil =>
    intro t ht
    by_cases hc : c = 0
    · simp [insertTerm,hc] at ht
    · simp [insertTerm,hc] at ht
      rw [ht]
      exact he
  | cons a ps ih =>
    obtain ⟨f,v⟩ := a
    have hf := hp (f,v) (by simp)
    have hps : WidthOK u ps := fun t ht => hp t (by simp [ht])
    intro t ht
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0
      · exact hps t (by simpa [insertTerm,hz] using ht)
      · have hmem : t = (e,c+v) ∨ t ∈ ps := by simpa [insertTerm,hz] using ht
        rcases hmem with hmem | hmem
        · rw [hmem]; exact he
        · exact hps t hmem
    · have hmem : t = (f,v) ∨ t ∈ insertTerm e c ps := by simpa [insertTerm,h] using ht
      rcases hmem with hmem | hmem
      · rw [hmem]; exact hf
      · exact ih hps t hmem

private theorem width_fold (f : Poly → α → Poly) (ps : List α) (acc : Poly)
    (ha : WidthOK u acc) (hf : ∀ a, WidthOK u a → ∀ x ∈ ps, WidthOK u (f a x)) :
    WidthOK u (ps.foldl f acc) := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    apply ih _ (hf acc ha x (by simp))
    intro a ha y hy
    exact hf a ha y (by simp [hy])

theorem width_add (u : Nat) (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    WidthOK u (add p q) := by
  unfold add
  apply width_fold _ _ _ hp
  intro a ha t ht
  exact width_insert u t.1 t.2 a (hq t ht) ha

theorem width_neg (u : Nat) (p : Poly) (hp : WidthOK u p) : WidthOK u (neg p) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact hp v hv

theorem width_mul (u : Nat) (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    WidthOK u (mul p q) := by
  unfold mul
  apply width_fold _ _ _ (by simp [WidthOK])
  intro a ha t ht
  obtain ⟨e,c⟩ := t
  apply width_fold _ _ _ ha
  intro b hb t ht'
  obtain ⟨f,v⟩ := t
  apply width_insert u _ _ _ _ hb
  rw [List.length_zipWith, hp (e,c) ht, hq (f,v) ht',Nat.min_self]

theorem width_product (u : Nat) (ps : List Poly) (h : ∀ p ∈ ps, WidthOK u p) :
    WidthOK u (product u ps) := by
  unfold product
  apply width_fold _ _ _ (width_scalar u 1)
  intro a ha p hp
  exact width_mul u a p ha (h p hp)

/-- Faithful term dimensions are enough; no degree or support assumption
beyond SchemeValid is needed to justify scalar units in the expansion. -/
theorem width_linearPart (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (remote : Bool)
    (i : I) (hi : i ∈ s.incidences) (x : Nat → Bool) :
    WidthOK s.width (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearPart
  dsimp only
  apply width_fold _ _ _ (width_scalar _ _)
  intro a ha t ht
  split
  · exact width_insert _ _ _ _ (h.markers i hi t ht).1 ha
  · exact ha

#print axioms scalar_mul_one
#print axioms scalar_mul_neg
#print axioms regroupProduct
#print axioms width_insert
#print axioms width_add
#print axioms width_neg
#print axioms width_mul
#print axioms width_product
#print axioms width_linearPart

end GIR.Counting.MarkedExpansion
