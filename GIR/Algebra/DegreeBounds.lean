import GIR.Algebra.CoefficientOwner
import GIR.Foundations.ResourceFold

/-! Support invariants for the actual sparse signed polynomial operations.
No positivity or canonical-key assumption is required. -/
namespace GIR.Algebra

/-- Predicate on every stored exponent, including zero coefficients and repeated keys. -/
def StoredExponentsSatisfy (P : Exponent → Prop) (p : Poly) : Prop :=
  ∀ t ∈ p, P t.1

theorem storedExponentsSatisfy_nil (P : Exponent → Prop) : StoredExponentsSatisfy P [] := by
  intro t ht; simp at ht

theorem storedExponentsSatisfy_mono {P Q : Exponent → Prop} {p : Poly}
    (hp : StoredExponentsSatisfy P p) (h : ∀ e, P e → Q e) : StoredExponentsSatisfy Q p :=
  fun t ht => h t.1 (hp t ht)

theorem storedExponentsSatisfy_insert {P : Exponent → Prop} (e : Exponent) (c : Int) (p : Poly)
    (he : P e) (hp : StoredExponentsSatisfy P p) : StoredExponentsSatisfy P (insertTerm e c p) := by
  induction p with
  | nil =>
    by_cases hz : c = 0 <;> simp [insertTerm,hz,StoredExponentsSatisfy,he]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    have hf := hp (f,v) (by simp)
    have hr : StoredExponentsSatisfy P p := fun t ht => hp t (by simp [ht])
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0
      · simpa [insertTerm,hz] using hr
      · intro t ht
        simp [insertTerm,hz] at ht
        rcases ht with rfl | ht
        · exact he
        · exact hr t ht
    · intro t ht
      simp [insertTerm,h] at ht
      rcases ht with rfl | ht
      · exact hf
      · exact ih hr t ht

theorem storedExponentsSatisfy_add {P : Exponent → Prop} (p q : Poly)
    (hp : StoredExponentsSatisfy P p) (hq : StoredExponentsSatisfy P q) : StoredExponentsSatisfy P (add p q) := by
  unfold add
  induction q generalizing p with
  | nil => exact hp
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons]
    exact ih _ (storedExponentsSatisfy_insert e c p (hq (e,c) (by simp)) hp)
      (fun t ht => hq t (by simp [ht]))

theorem storedExponentsSatisfy_neg {P : Exponent → Prop} (p : Poly)
    (hp : StoredExponentsSatisfy P p) : StoredExponentsSatisfy P (neg p) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact hp v hv

theorem storedExponentsSatisfy_scalar {P : Exponent → Prop} (u : Nat) (c : Int)
    (h : P (List.replicate u 0)) : StoredExponentsSatisfy P (scalar u c) :=
  storedExponentsSatisfy_insert _ _ _ h (storedExponentsSatisfy_nil P)

private theorem supported_mulRow {P Q : Exponent → Prop} (e : Exponent)
    (c : Int) (q acc : Poly) (hq : StoredExponentsSatisfy P q) (ha : StoredExponentsSatisfy Q acc)
    (h : ∀ f, P f → Q (List.zipWith (·+·) e f)) :
    StoredExponentsSatisfy Q (q.foldl (fun a (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) := by
  induction q generalizing acc with
  | nil => exact ha
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    simp only [List.foldl_cons]
    exact ih _ (fun t ht => hq t (by simp [ht]))
      (storedExponentsSatisfy_insert _ _ _ (h f (hq (f,v) (by simp))) ha)

private theorem supported_mulFold {P Q R : Exponent → Prop} (p q acc : Poly)
    (hp : StoredExponentsSatisfy P p) (hq : StoredExponentsSatisfy Q q) (ha : StoredExponentsSatisfy R acc)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    StoredExponentsSatisfy R (p.foldl (fun a (e,c) => q.foldl
      (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) := by
  induction p generalizing acc with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons]
    exact ih _ (fun t ht => hp t (by simp [ht]))
      (supported_mulRow e c q acc hq ha (fun f hf => h e f (hp (e,c) (by simp)) hf))

theorem storedExponentsSatisfy_mul {P Q R : Exponent → Prop} (p q : Poly)
    (hp : StoredExponentsSatisfy P p) (hq : StoredExponentsSatisfy Q q)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    StoredExponentsSatisfy R (mul p q) :=
  supported_mulFold p q [] hp hq (storedExponentsSatisfy_nil R) h

/-- Equal widths prevent zipWith from silently dropping coordinates. -/
theorem exponent_zipAdd_sum_eq (e f : Exponent) (h : e.length = f.length) :
    (List.zipWith (·+·) e f).sum = e.sum + f.sum := by
  induction e generalizing f with
  | nil => cases f <;> simp_all
  | cons a e ih =>
    cases f with
    | nil => simp at h
    | cons b f =>
      have hh : e.length = f.length := by simpa using h
      simp [ih f hh]
      omega

theorem exponent_zipAdd_axis_eq (e f : Exponent) (axis : Nat)
    (he : axis < e.length) (hf : axis < f.length) :
    (List.zipWith (·+·) e f)[axis]! = e[axis]! + f[axis]! := by
  have hz : axis < (List.zipWith (·+·) e f).length := by
    rw [List.length_zipWith]; omega
  simp only [getElem!_pos,he,hf,hz,List.getElem_zipWith]

/-- Upper bound on total degree and lower bound on the chosen axis,
with exact exponent width. The lower bound is vacuous for an invalid axis;
applications requiring it must supply axis < width. -/
def DegreeBounds (width axis totalUpper axisLower : Nat) (p : Poly) : Prop :=
  StoredExponentsSatisfy (fun e => e.length = width ∧ e.sum ≤ totalUpper ∧
    (axis < width → axisLower ≤ e[axis]!)) p

theorem degreeBounds_nil (w a hi lo : Nat) : DegreeBounds w a hi lo [] :=
  storedExponentsSatisfy_nil _

theorem degreeBounds_mono {w a hi lo hi' lo' : Nat} {p : Poly}
    (hp : DegreeBounds w a hi lo p) (hu : hi ≤ hi') (hl : lo' ≤ lo) :
    DegreeBounds w a hi' lo' p :=
  storedExponentsSatisfy_mono hp (fun _ h => ⟨h.1,Nat.le_trans h.2.1 hu,fun ha => Nat.le_trans hl (h.2.2 ha)⟩)

theorem degreeBounds_add {w a hi lo : Nat} (p q : Poly)
    (hp : DegreeBounds w a hi lo p) (hq : DegreeBounds w a hi lo q) :
    DegreeBounds w a hi lo (add p q) := storedExponentsSatisfy_add p q hp hq

theorem degreeBounds_fold_add_if (w a hi lo : Nat) (xs : List α) (f : α → Poly)
    (ok : α → Bool) (acc : Poly) (ha : DegreeBounds w a hi lo acc)
    (hf : ∀ x ∈ xs, DegreeBounds w a hi lo (f x)) :
    DegreeBounds w a hi lo (xs.foldl (fun p x => if ok x then add p (f x) else p) acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hf y (by simp [hy]))
    split
    · exact degreeBounds_add _ _ ha (hf x (by simp))
    · exact ha

/-- Finite sums preserve a shared degree window, including the empty sum. -/
theorem degreeBounds_sumPolys {w a hi lo : Nat} (ps : List Poly)
    (hp : ∀ p ∈ ps, DegreeBounds w a hi lo p) :
    DegreeBounds w a hi lo (sumPolys ps) :=
  degreeBounds_fold_add_if w a hi lo ps id (fun _ => true) [] (degreeBounds_nil w a hi lo) hp

theorem degreeBounds_neg {w a hi lo : Nat} (p : Poly)
    (hp : DegreeBounds w a hi lo p) : DegreeBounds w a hi lo (neg p) := storedExponentsSatisfy_neg p hp

theorem degreeBounds_scalar (w a : Nat) (c : Int) : DegreeBounds w a 0 0 (scalar w c) := by
  apply storedExponentsSatisfy_scalar
  simp

theorem degreeBounds_mul {w a h₁ h₂ l₁ l₂ : Nat} (p q : Poly)
    (hp : DegreeBounds w a h₁ l₁ p) (hq : DegreeBounds w a h₂ l₂ q) :
    DegreeBounds w a (h₁+h₂) (l₁+l₂) (mul p q) := by
  unfold DegreeBounds
  refine storedExponentsSatisfy_mul (R := fun e => e.length = w ∧ e.sum ≤ h₁+h₂ ∧ (a < w → l₁+l₂ ≤ e[a]!)) p q hp hq ?_
  intro e f he hf
  refine ⟨by simp [List.length_zipWith,he.1,hf.1], ?_, ?_⟩
  · rw [exponent_zipAdd_sum_eq e f (he.1.trans hf.1.symm)]
    omega
  · intro ha
    rw [exponent_zipAdd_axis_eq e f a (by simpa [he.1] using ha) (by simpa [hf.1] using ha)]
    have hle := he.2.2 ha
    have hlf := hf.2.2 ha
    omega

/-- Product over factors carrying individual degree windows. Annotation is
proof-only; the executable still uses the original list of polynomials. -/
private theorem degreeWindow_fold (w a : Nat) (fs : List (Poly × Nat × Nat))
    (p : Poly) (hi lo : Nat) (hp : DegreeBounds w a hi lo p)
    (hf : ∀ t ∈ fs, DegreeBounds w a t.2.1 t.2.2 t.1) :
    DegreeBounds w a (hi+(fs.map fun t => t.2.1).sum) (lo+(fs.map fun t => t.2.2).sum)
      ((fs.map Prod.fst).foldl mul p) := by
  induction fs generalizing p hi lo with
  | nil => simpa using hp
  | cons t fs ih =>
    have ht := hf t (by simp)
    have hr := ih (mul p t.1) (hi+t.2.1) (lo+t.2.2) (degreeBounds_mul p t.1 hp ht)
      (fun s hs => hf s (by simp [hs]))
    simpa [Nat.add_assoc] using hr

theorem degreeBounds_product (w a : Nat) (fs : List (Poly × Nat × Nat))
    (hf : ∀ t ∈ fs, DegreeBounds w a t.2.1 t.2.2 t.1) :
    DegreeBounds w a ((fs.map fun t => t.2.1).sum) ((fs.map fun t => t.2.2).sum)
      (product w (fs.map Prod.fst)) := by
  simpa [product] using degreeWindow_fold w a fs (scalar w 1) 0 0 (degreeBounds_scalar w a 1) hf

/-- Every stored term has an owner once the aggregate budget is discharged. -/
theorem degreeBounds_owner_exists {w a cap lo : Nat} {p : Poly}
    (hp : DegreeBounds w a (w*cap) lo p) (hw : 0 < w) :
    ∀ t ∈ p, ∃ i, owner cap t.1 = some i ∧ i < w ∧ t.1[i]! ≤ cap := by
  intro t ht
  have hd := hp t ht
  obtain ⟨i,hi,hil,hic⟩ := owner_exists_of_totalDegree_le cap t.1 (by simpa [hd.1] using hw)
    (by simpa [hd.1] using hd.2.1)
  exact ⟨i,hi,by simpa [hd.1] using hil,hic⟩

/-- Structural exclusion: no stored exponent can be owned by this axis
when its coordinate lower bound exceeds the inclusive cutoff. -/
theorem owner_ne_of_axisDegree_gt_cap {w a hi lo cap : Nat} {p : Poly}
    (hp : DegreeBounds w a hi lo p) (ha : a < w) (hc : cap < lo) :
    ∀ t ∈ p, owner cap t.1 ≠ some a := by
  intro t ht ho
  have hl := (hp t ht).2.2 ha
  have hu := (owner_eq_some_implies_firstEligible cap t.1 a ho).2.1
  omega

theorem ownerFilter_eq_nil_of_axisDegree_gt_cap {w a hi lo cap : Nat} {p : Poly}
    (hp : DegreeBounds w a hi lo p) (ha : a < w) (hc : cap < lo) :
    p.filter (fun (e,_) => owner cap e == some a) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t ht
  simp [owner_ne_of_axisDegree_gt_cap hp ha hc t ht]

#print axioms degreeBounds_fold_add_if
#print axioms degreeBounds_sumPolys
#print axioms degreeBounds_owner_exists
#print axioms ownerFilter_eq_nil_of_axisDegree_gt_cap
#print axioms storedExponentsSatisfy_insert
#print axioms storedExponentsSatisfy_add
#print axioms storedExponentsSatisfy_mul
#print axioms exponent_zipAdd_sum_eq
#print axioms exponent_zipAdd_axis_eq
#print axioms degreeBounds_scalar
#print axioms degreeBounds_mul
#print axioms degreeBounds_product


/-- One occurrence-preserving fold invariant for any exponent predicate. -/
theorem storedExponentsSatisfy_fold {P : Exponent → Prop}
    (f : Poly → α → Poly) (xs : List α) (acc : Poly)
    (ha : StoredExponentsSatisfy P acc)
    (hf : ∀ a, StoredExponentsSatisfy P a → ∀ x ∈ xs,
      StoredExponentsSatisfy P (f a x)) :
    StoredExponentsSatisfy P (xs.foldl f acc) := by
  exact GIR.foldl_preserves (StoredExponentsSatisfy P) f xs acc ha
    (fun p x hx hp => hf p hp x hx)

/-- Width is the specialization of stored support to the exponent length. -/
def WidthOK (u : Nat) (p : Poly) : Prop :=
  StoredExponentsSatisfy (fun e => e.length = u) p

theorem width_scalar (u : Nat) (z : Int) : WidthOK u (scalar u z) :=
  storedExponentsSatisfy_scalar u z (by simp)

theorem width_add (u : Nat) (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    WidthOK u (add p q) :=
  storedExponentsSatisfy_add p q hp hq

theorem width_neg (u : Nat) (p : Poly) (hp : WidthOK u p) : WidthOK u (neg p) :=
  storedExponentsSatisfy_neg p hp

theorem width_mul (u : Nat) (p q : Poly) (hp : WidthOK u p) (hq : WidthOK u q) :
    WidthOK u (mul p q) := by
  unfold WidthOK
  refine storedExponentsSatisfy_mul (R := fun e => e.length = u) p q hp hq ?_
  intro e f he hf
  simp [List.length_zipWith, he, hf]

theorem width_fold_product (u : Nat) (ps : List Poly) (a : Poly) (ha : WidthOK u a)
    (hp : ∀ p ∈ ps, WidthOK u p) : WidthOK u (ps.foldl mul a) :=
  storedExponentsSatisfy_fold mul ps a ha (fun acc hacc p hp' =>
    width_mul u acc p hacc (hp p hp'))

theorem width_product (u : Nat) (ps : List Poly) (h : ∀ p ∈ ps, WidthOK u p) :
    WidthOK u (product u ps) :=
  width_fold_product u ps (scalar u 1) (width_scalar u 1) h

#print axioms storedExponentsSatisfy_fold
#print axioms width_mul
#print axioms width_product

/-- Forget numerical bounds without proving width a second time. -/
theorem degreeBounds_width {w a hi lo : Nat} {p : Poly}
    (hp : DegreeBounds w a hi lo p) : WidthOK w p :=
  storedExponentsSatisfy_mono hp (fun _ h => h.1)

/-- Extend an arbitrary product accumulator by a mapped list of factors,
charging the two degree bounds independently, once per occurrence. -/
theorem degreeBounds_fold_map (w a : Nat) (xs : List α) (f : α → Poly)
    (upper lower : α → Nat) (p : Poly) (hi lo : Nat)
    (hp : DegreeBounds w a hi lo p)
    (hf : ∀ x ∈ xs, DegreeBounds w a (upper x) (lower x) (f x)) :
    DegreeBounds w a (hi + (xs.map upper).sum) (lo + (xs.map lower).sum)
      ((xs.map f).foldl mul p) := by
  rw [List.foldl_map]
  have h := GIR.ResourceAlgebra.foldl_preserves
    (GIR.ResourceAlgebra.natAdd.product GIR.ResourceAlgebra.natAdd)
    xs (fun acc x => mul acc (f x)) (fun x => (upper x, lower x))
    (fun acc q => DegreeBounds w a q.1 q.2 acc) p (hi, lo) hp
    (fun x hx acc q ha => degreeBounds_mul acc (f x) ha (hf x hx))
  simp only [GIR.ResourceAlgebra.total_product, GIR.ResourceAlgebra.total_natAdd] at h
  exact h

/-- Canonical mapped product theorem. No auxiliary annotated polynomial list. -/
theorem degreeBounds_product_map (w a : Nat) (xs : List α) (f : α → Poly)
    (upper lower : α → Nat)
    (hf : ∀ x ∈ xs, DegreeBounds w a (upper x) (lower x) (f x)) :
    DegreeBounds w a (xs.map upper).sum (xs.map lower).sum (product w (xs.map f)) := by
  simpa [product] using degreeBounds_fold_map w a xs f upper lower
    (scalar w 1) 0 0 (degreeBounds_scalar w a 1) hf

/-- Concatenate two differently typed domains without constructing a
tagged or annotated list of polynomials. -/
theorem degreeBounds_product_append (w a : Nat) (xs : List α) (ys : List β)
    (f : α → Poly) (g : β → Poly) (hi lo : α → Nat) (hj lj : β → Nat)
    (hf : ∀ x ∈ xs, DegreeBounds w a (hi x) (lo x) (f x))
    (hg : ∀ y ∈ ys, DegreeBounds w a (hj y) (lj y) (g y)) :
    DegreeBounds w a ((xs.map hi).sum + (ys.map hj).sum)
      ((xs.map lo).sum + (ys.map lj).sum) (product w (xs.map f ++ ys.map g)) := by
  unfold product
  rw [List.foldl_append]
  exact degreeBounds_fold_map w a ys g hj lj _ _ _
    (degreeBounds_product_map w a xs f hi lo hf) hg

#print axioms degreeBounds_fold_map
#print axioms degreeBounds_product_append

end GIR.Algebra
