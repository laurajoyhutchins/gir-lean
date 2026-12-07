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

theorem one_mul_equiv_of_width (u : Nat) (p : Poly) (hp : WidthOK u p) :
    PolyEq (mul (scalar u 1) p) p := by
  intro w
  rw [observe_mul,observe_scalar,Int.one_mul]
  apply observe_on_support
  intro t ht
  rw [zip_zero t.1 u (hp t ht)]

theorem negOne_mul_equiv_neg_of_width (u : Nat) (p : Poly) (hp : WidthOK u p) :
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

theorem fold_mul_congr (ps : List Poly) (a b : Poly) (h : PolyEq a b) :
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
theorem product_optionalFactors_equiv_separated (u : Nat) (ps : List (Poly × Option Poly)) :
    PolyEq (product u (ps.map combinedFactor))
      (mul (product u (ps.map Prod.fst)) (product u (ps.filterMap Prod.snd))) := by
  unfold product
  apply polyEq_trans (fold_mul_congr _ _ _ (polyEq_symm (one_mul_equiv_of_width u _ (width_scalar u 1))))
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

#print axioms one_mul_equiv_of_width
#print axioms negOne_mul_equiv_neg_of_width
#print axioms product_optionalFactors_equiv_separated
#print axioms width_insert
#print axioms width_add
#print axioms width_neg
#print axioms width_mul
#print axioms width_product
#print axioms width_linearPart

def selectedLocal (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool) : Poly :=
  if z.2 then scalar s.width (if s.positive z.1 then -1 else 1) else
    let l := schemeLinearPart s eta axis false z.1 x
    if s.positive z.1 then add (scalar s.width 1) (neg l) else l

def selectedRemote (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool) : Option Poly :=
  if z.2 then some (schemeLinearPart s eta axis true z.1 x) else none

def selectedBranch (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool) : Poly :=
  if z.2 then (unsatisfiedBranches s eta axis z.1 x).2 else (unsatisfiedBranches s eta axis z.1 x).1

theorem chosenFactors_zip (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (ins : List (I × Bool)) :
    chosenFactors (ins.map fun z => unsatisfiedBranches s eta axis z.1 x) (ins.map Prod.snd) =
      ins.map (selectedBranch s eta axis x) := by
  induction ins with
  | nil => rfl
  | cons z zs ih =>
    unfold chosenFactors at ih
    simp only [List.map_cons,chosenFactors,List.zipWith_cons_cons,selectedBranch]
    rw [ih]

private theorem selectedLocal_width (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool)
    (hz : z.1 ∈ s.incidences) : WidthOK s.width (selectedLocal s eta axis x z) := by
  unfold selectedLocal
  split
  · exact width_scalar _ _
  · dsimp only
    split
    · exact width_add _ _ _ (width_scalar _ _) (width_neg _ _ (width_linearPart s n cap f h eta axis false z.1 hz x))
    · exact width_linearPart s n cap f h eta axis false z.1 hz x

private theorem selectedRemote_empty (s : Scheme I H) (eta : H) (axis : Nat) (x : Nat → Bool) (ins : List (I × Bool))
    (h : ins.any Prod.snd = false) : ins.filterMap (selectedRemote s eta axis x) = [] := by
  induction ins with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at h
    simp [selectedRemote,h.1,ih h.2]

theorem any_map_snd (ins : List (I × Bool)) : (ins.map Prod.snd).any id = ins.any Prod.snd := by
  induction ins with
  | nil => rfl
  | cons z zs ih => simp [ih]

private theorem selectedBranch_split (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool)
    (hz : z.1 ∈ s.incidences) : PolyEq (selectedBranch s eta axis x z)
      (combinedFactor (selectedLocal s eta axis x z,selectedRemote s eta axis x z)) := by
  have hw := width_linearPart s n cap f h eta axis true z.1 hz x
  cases hb : z.2 <;> cases hp : s.positive z.1
  · simp [selectedBranch,selectedLocal,selectedRemote,combinedFactor,unsatisfiedBranches,hb,hp,PolyEq]
  · simp [selectedBranch,selectedLocal,selectedRemote,combinedFactor,unsatisfiedBranches,hb,hp,PolyEq]
  · simpa [selectedBranch,selectedLocal,selectedRemote,combinedFactor,unsatisfiedBranches,hb,hp] using
      polyEq_symm (one_mul_equiv_of_width s.width _ hw)
  · simpa [selectedBranch,selectedLocal,selectedRemote,combinedFactor,unsatisfiedBranches,hb,hp] using
      polyEq_symm (negOne_mul_equiv_neg_of_width s.width _ hw)

theorem product_map_congr (u : Nat) (xs : List α) (f g : α → Poly)
    (h : ∀ i ∈ xs, PolyEq (f i) (g i)) : PolyEq (product u (xs.map f)) (product u (xs.map g)) := by
  have aux (acc : Poly) : PolyEq ((xs.map f).foldl mul acc) ((xs.map g).foldl mul acc) := by
    induction xs generalizing acc with
    | nil => exact polyEq_refl _
    | cons i xs ih =>
      simp only [List.map_cons,List.foldl_cons]
      apply polyEq_trans (ih (fun j hj => h j (by simp [hj])) _)
      exact fold_mul_congr _ _ _ (polyEq_mul (polyEq_refl acc) (h i (by simp)))
  exact aux _

private theorem neg_mul_left (a b : Poly) : PolyEq (mul (neg a) b) (neg (mul a b)) := by
  intro w
  rw [observe_mul,observe_neg,observe_neg,observe_mul]

/-- Exact correspondence of the selected clause to the actual executable
clause part times its selected remote factors. Each occurrence is retained,
including duplicate incidences; the constant term is restored only when
no remote factor was selected. -/
theorem selectedClause_equiv_local_mul_remote (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (eta : H) (axis row : Nat) (selected : List (I × Bool)) (x : Nat → Bool)
    (hs : ∀ z ∈ selected, z.1 ∈ s.incidences) :
    let ins := selected.filter (fun e => (s.edge e.1).1 == row)
    PolyEq (selectedClause s.width (ins.map fun z => unsatisfiedBranches s eta axis z.1 x) (ins.map Prod.snd))
      (mul (schemeClausePart s eta axis row selected x)
        (product s.width (ins.filterMap (selectedRemote s eta axis x)))) := by
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let l := selectedLocal s eta axis x
  let r := selectedRemote s eta axis x
  let a := product s.width (ins.map l)
  let b := product s.width (ins.filterMap r)
  have hm : ∀ z ∈ ins, z.1 ∈ s.incidences := fun z hz => hs z (List.mem_filter.mp hz).1
  have hreg : PolyEq (product s.width (ins.map (selectedBranch s eta axis x))) (mul a b) := by
    apply polyEq_trans (product_map_congr _ _ _ _ (fun z hz => selectedBranch_split s n cap f h eta axis x z (hm z hz)))
    have h' := product_optionalFactors_equiv_separated s.width (ins.map fun z => (l z,r z))
    simpa only [List.map_map,List.filterMap_map,Function.comp_def,a,b,Prod.fst,Prod.snd] using h'
  change PolyEq (selectedClause s.width _ _) (mul (schemeClausePart s eta axis row selected x) b)
  unfold selectedClause
  dsimp only
  rw [chosenFactors_zip,any_map_snd]
  change PolyEq (if ins.any Prod.snd then neg (product s.width (ins.map (selectedBranch s eta axis x))) else add (scalar s.width 1) (neg (product s.width (ins.map (selectedBranch s eta axis x))))) (mul (if ins.any Prod.snd then neg a else add (scalar s.width 1) (neg a)) b)
  cases hb : ins.any Prod.snd
  · simp only [Bool.false_eq_true,ite_false]
    have hr : ins.filterMap r = [] := selectedRemote_empty s eta axis x ins hb
    have hb' : b = scalar s.width 1 := by simp [b,hr,product]
    have ha : WidthOK s.width a := by
      apply width_product
      intro p hp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
      exact selectedLocal_width s n cap f h eta axis x z (hm z hz)
    have hunit : PolyEq (mul a b) a := by
      rw [hb']
      exact polyEq_trans (polyEq_mul_comm _ _) (one_mul_equiv_of_width _ _ ha)
    have hprod := polyEq_trans hreg hunit
    apply polyEq_trans (show PolyEq _ (add (scalar s.width 1) (neg a)) from fun w => by rw [observe_add,observe_add,observe_neg,observe_neg,hprod w])
    rw [hb']
    exact polyEq_symm (polyEq_trans (polyEq_mul_comm _ _) (one_mul_equiv_of_width _ _ (width_add _ _ _ (width_scalar _ _) (width_neg _ _ ha))))
  · simp only [ite_true]
    exact polyEq_trans (fun w => by rw [observe_neg,observe_neg,hreg w]) (polyEq_symm (neg_mul_left a b))

#print axioms selectedClause_equiv_local_mul_remote

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev selectedClause_split := @selectedClause_equiv_local_mul_remote
abbrev scalar_mul_one := @one_mul_equiv_of_width
abbrev scalar_mul_neg := @negOne_mul_equiv_neg_of_width
abbrev regroupProduct := @product_optionalFactors_equiv_separated


end GIR.Counting.MarkedExpansion
