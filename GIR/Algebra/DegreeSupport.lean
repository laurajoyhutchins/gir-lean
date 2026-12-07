import GIR.Algebra.Ownership

/-! Support invariants for the actual sparse signed polynomial operations.
No positivity or canonical-key assumption is required. -/
namespace GIR.Counting

def Supported (P : Exponent → Prop) (p : Poly) : Prop :=
  ∀ t ∈ p, P t.1

theorem supported_nil (P : Exponent → Prop) : Supported P [] := by
  intro t ht; simp at ht

theorem supported_mono {P Q : Exponent → Prop} {p : Poly}
    (hp : Supported P p) (h : ∀ e, P e → Q e) : Supported Q p :=
  fun t ht => h t.1 (hp t ht)

theorem supported_insert {P : Exponent → Prop} (e : Exponent) (c : Int) (p : Poly)
    (he : P e) (hp : Supported P p) : Supported P (insertTerm e c p) := by
  induction p with
  | nil =>
    by_cases hz : c = 0 <;> simp [insertTerm,hz,Supported,he]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    have hf := hp (f,v) (by simp)
    have hr : Supported P p := fun t ht => hp t (by simp [ht])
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

theorem supported_add {P : Exponent → Prop} (p q : Poly)
    (hp : Supported P p) (hq : Supported P q) : Supported P (add p q) := by
  unfold add
  induction q generalizing p with
  | nil => exact hp
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons]
    exact ih _ (supported_insert e c p (hq (e,c) (by simp)) hp)
      (fun t ht => hq t (by simp [ht]))

theorem supported_neg {P : Exponent → Prop} (p : Poly)
    (hp : Supported P p) : Supported P (neg p) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact hp v hv

theorem supported_scalar {P : Exponent → Prop} (u : Nat) (c : Int)
    (h : P (List.replicate u 0)) : Supported P (scalar u c) :=
  supported_insert _ _ _ h (supported_nil P)

private theorem supported_mulRow {P Q : Exponent → Prop} (e : Exponent)
    (c : Int) (q acc : Poly) (hq : Supported P q) (ha : Supported Q acc)
    (h : ∀ f, P f → Q (List.zipWith (·+·) e f)) :
    Supported Q (q.foldl (fun a (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) a) acc) := by
  induction q generalizing acc with
  | nil => exact ha
  | cons t q ih =>
    rcases t with ⟨f,v⟩
    simp only [List.foldl_cons]
    exact ih _ (fun t ht => hq t (by simp [ht]))
      (supported_insert _ _ _ (h f (hq (f,v) (by simp))) ha)

private theorem supported_mulFold {P Q R : Exponent → Prop} (p q acc : Poly)
    (hp : Supported P p) (hq : Supported Q q) (ha : Supported R acc)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    Supported R (p.foldl (fun a (e,c) => q.foldl
      (fun b (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) b) a) acc) := by
  induction p generalizing acc with
  | nil => exact ha
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    simp only [List.foldl_cons]
    exact ih _ (fun t ht => hp t (by simp [ht]))
      (supported_mulRow e c q acc hq ha (fun f hf => h e f (hp (e,c) (by simp)) hf))

theorem supported_mul {P Q R : Exponent → Prop} (p q : Poly)
    (hp : Supported P p) (hq : Supported Q q)
    (h : ∀ e f, P e → Q f → R (List.zipWith (·+·) e f)) :
    Supported R (mul p q) :=
  supported_mulFold p q [] hp hq (supported_nil R) h

/-- Equal widths prevent zipWith from silently dropping coordinates. -/
theorem exponent_sum_zip (e f : Exponent) (h : e.length = f.length) :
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

theorem exponent_axis_zip (e f : Exponent) (axis : Nat)
    (he : axis < e.length) (hf : axis < f.length) :
    (List.zipWith (·+·) e f)[axis]! = e[axis]! + f[axis]! := by
  have hz : axis < (List.zipWith (·+·) e f).length := by
    rw [List.length_zipWith]; omega
  simp only [getElem!_pos,he,hf,hz,List.getElem_zipWith]

/-- Upper bound on total degree and lower bound on the chosen axis,
with exact exponent width. The lower bound is vacuous for an invalid axis;
applications requiring it must supply axis < width. -/
def DegreeWindow (width axis upper lower : Nat) (p : Poly) : Prop :=
  Supported (fun e => e.length = width ∧ e.sum ≤ upper ∧
    (axis < width → lower ≤ e[axis]!)) p

theorem degreeWindow_nil (w a hi lo : Nat) : DegreeWindow w a hi lo [] :=
  supported_nil _

theorem degreeWindow_mono {w a hi lo hi' lo' : Nat} {p : Poly}
    (hp : DegreeWindow w a hi lo p) (hu : hi ≤ hi') (hl : lo' ≤ lo) :
    DegreeWindow w a hi' lo' p :=
  supported_mono hp (fun _ h => ⟨h.1,Nat.le_trans h.2.1 hu,fun ha => Nat.le_trans hl (h.2.2 ha)⟩)

theorem degreeWindow_add {w a hi lo : Nat} (p q : Poly)
    (hp : DegreeWindow w a hi lo p) (hq : DegreeWindow w a hi lo q) :
    DegreeWindow w a hi lo (add p q) := supported_add p q hp hq

theorem degreeWindow_fold_add_if (w a hi lo : Nat) (xs : List α) (f : α → Poly)
    (ok : α → Bool) (acc : Poly) (ha : DegreeWindow w a hi lo acc)
    (hf : ∀ x ∈ xs, DegreeWindow w a hi lo (f x)) :
    DegreeWindow w a hi lo (xs.foldl (fun p x => if ok x then add p (f x) else p) acc) := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun y hy => hf y (by simp [hy]))
    split
    · exact degreeWindow_add _ _ ha (hf x (by simp))
    · exact ha

/-- Finite sums preserve a shared degree window, including the empty sum. -/
theorem degreeWindow_sumPolys {w a hi lo : Nat} (ps : List Poly)
    (hp : ∀ p ∈ ps, DegreeWindow w a hi lo p) :
    DegreeWindow w a hi lo (sumPolys ps) :=
  degreeWindow_fold_add_if w a hi lo ps id (fun _ => true) [] (degreeWindow_nil w a hi lo) hp

theorem degreeWindow_neg {w a hi lo : Nat} (p : Poly)
    (hp : DegreeWindow w a hi lo p) : DegreeWindow w a hi lo (neg p) := supported_neg p hp

theorem degreeWindow_scalar (w a : Nat) (c : Int) : DegreeWindow w a 0 0 (scalar w c) := by
  apply supported_scalar
  simp

theorem degreeWindow_mul {w a h₁ h₂ l₁ l₂ : Nat} (p q : Poly)
    (hp : DegreeWindow w a h₁ l₁ p) (hq : DegreeWindow w a h₂ l₂ q) :
    DegreeWindow w a (h₁+h₂) (l₁+l₂) (mul p q) := by
  unfold DegreeWindow
  refine supported_mul (R := fun e => e.length = w ∧ e.sum ≤ h₁+h₂ ∧ (a < w → l₁+l₂ ≤ e[a]!)) p q hp hq ?_
  intro e f he hf
  refine ⟨by simp [List.length_zipWith,he.1,hf.1], ?_, ?_⟩
  · rw [exponent_sum_zip e f (he.1.trans hf.1.symm)]
    omega
  · intro ha
    rw [exponent_axis_zip e f a (by simpa [he.1] using ha) (by simpa [hf.1] using ha)]
    have hle := he.2.2 ha
    have hlf := hf.2.2 ha
    omega

/-- Product over factors carrying individual degree windows. Annotation is
proof-only; the executable still uses the original list of polynomials. -/
private theorem degreeWindow_fold (w a : Nat) (fs : List (Poly × Nat × Nat))
    (p : Poly) (hi lo : Nat) (hp : DegreeWindow w a hi lo p)
    (hf : ∀ t ∈ fs, DegreeWindow w a t.2.1 t.2.2 t.1) :
    DegreeWindow w a (hi+(fs.map fun t => t.2.1).sum) (lo+(fs.map fun t => t.2.2).sum)
      ((fs.map Prod.fst).foldl mul p) := by
  induction fs generalizing p hi lo with
  | nil => simpa using hp
  | cons t fs ih =>
    have ht := hf t (by simp)
    have hr := ih (mul p t.1) (hi+t.2.1) (lo+t.2.2) (degreeWindow_mul p t.1 hp ht)
      (fun s hs => hf s (by simp [hs]))
    simpa [Nat.add_assoc] using hr

theorem degreeWindow_product (w a : Nat) (fs : List (Poly × Nat × Nat))
    (hf : ∀ t ∈ fs, DegreeWindow w a t.2.1 t.2.2 t.1) :
    DegreeWindow w a ((fs.map fun t => t.2.1).sum) ((fs.map fun t => t.2.2).sum)
      (product w (fs.map Prod.fst)) := by
  simpa [product] using degreeWindow_fold w a fs (scalar w 1) 0 0 (degreeWindow_scalar w a 1) hf

/-- Every stored term has an owner once the aggregate budget is discharged. -/
theorem degreeWindow_owner_exists {w a cap lo : Nat} {p : Poly}
    (hp : DegreeWindow w a (w*cap) lo p) (hw : 0 < w) :
    ∀ t ∈ p, ∃ i, owner cap t.1 = some i ∧ i < w ∧ t.1[i]! ≤ cap := by
  intro t ht
  have hd := hp t ht
  obtain ⟨i,hi,hil,hic⟩ := owner_exists cap t.1 (by simpa [hd.1] using hw)
    (by simpa [hd.1] using hd.2.1)
  exact ⟨i,hi,by simpa [hd.1] using hil,hic⟩

/-- Structural exclusion: no stored exponent can be owned by this axis
when its coordinate lower bound exceeds the inclusive cutoff. -/
theorem degreeWindow_owner_excluded {w a hi lo cap : Nat} {p : Poly}
    (hp : DegreeWindow w a hi lo p) (ha : a < w) (hc : cap < lo) :
    ∀ t ∈ p, owner cap t.1 ≠ some a := by
  intro t ht ho
  have hl := (hp t ht).2.2 ha
  have hu := (owner_some_spec cap t.1 a ho).2.1
  omega

theorem degreeWindow_filter_empty {w a hi lo cap : Nat} {p : Poly}
    (hp : DegreeWindow w a hi lo p) (ha : a < w) (hc : cap < lo) :
    p.filter (fun (e,_) => owner cap e == some a) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t ht
  simp [degreeWindow_owner_excluded hp ha hc t ht]

#print axioms degreeWindow_fold_add_if
#print axioms degreeWindow_sumPolys
#print axioms degreeWindow_owner_exists
#print axioms degreeWindow_filter_empty
#print axioms supported_insert
#print axioms supported_add
#print axioms supported_mul
#print axioms exponent_sum_zip
#print axioms exponent_axis_zip
#print axioms degreeWindow_scalar
#print axioms degreeWindow_mul
#print axioms degreeWindow_product

end GIR.Counting
