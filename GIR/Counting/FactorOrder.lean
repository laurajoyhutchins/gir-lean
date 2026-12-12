import GIR.Counting.RemoteFactorRegrouping
import GIR.Counting.AssignmentMultiplicity

open GIR.Algebra

/-! Multiplicity-preserving grouping and binary selection reindexing.
Neither requires a decidable equality on incidence identifiers. -/
namespace GIR.Counting.MarkedExpansion
open GIR.RobustRetrieval ClusterEnumeration

/-- Partition by a finite duplicate-free key list, retaining every occurrence. -/
theorem groupByKey_perm_of_coverage (key : α → Nat) (ks : List Nat) (xs : List α)
    (hn : ks.Nodup) (hc : ∀ x ∈ xs, key x ∈ ks) :
    (ks.flatMap fun k => xs.filter fun x => key x == k).Perm xs := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => exact False.elim (by simpa using hc x (by simp))
  | cons k ks ih =>
    have hn' := List.nodup_cons.mp hn
    let rest := xs.filter fun x => !(key x == k)
    have hrest : ∀ x ∈ rest, key x ∈ ks := by
      intro x hx
      have hh := List.mem_filter.mp hx
      have hnkey : key x ≠ k := by simpa using hh.2
      rcases List.mem_cons.mp (hc x hh.1) with he | he
      · exact False.elim (hnkey he)
      · exact he
    have he : (ks.flatMap fun j => xs.filter fun x => key x == j) =
        ks.flatMap (fun j => rest.filter fun x => key x == j) := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro j hj
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : key x = j
      · simp [hx, show j ≠ k from fun h => hn'.1 (h ▸ hj)]
      · simp [hx]
    rw [List.flatMap_cons,he]
    exact ((ih rest hn'.2 hrest).append_left _).trans (List.filter_append_perm _ _)

def taggedMasks : List α → List (List (α × Bool))
  | [] => [[]]
  | a::as => (taggedMasks as).map ((a,false):: ·) ++ (taggedMasks as).map ((a,true):: ·)

theorem taggedMasks_words (xs : List α) :
    taggedMasks xs = (words xs.length).map (xs.zip ·) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [taggedMasks, words, ih, List.map_append, List.map_map, Function.comp_def]

def selectionSum (xs : List α) (f : List (α × Bool) → Int) : Int :=
  ((taggedMasks xs).map f).sum

theorem selectionSum_cons (a : α) (as : List α) (f : List (α × Bool) → Int) :
    selectionSum (a::as) f = selectionSum as (fun zs => f ((a,false)::zs)) +
      selectionSum as (fun zs => f ((a,true)::zs)) := by
  simp [selectionSum,taggedMasks,List.map_append,List.map_map,Function.comp_def]

/-- Reordering occurrences preserves sums of permutation-invariant observables. -/
theorem selectionSum_perm {xs ys : List α} (p : xs.Perm ys)
    (f : List (α × Bool) → Int) (hf : ∀ a b, a.Perm b → f a = f b) :
    selectionSum xs f = selectionSum ys f := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    rw [selectionSum_cons,selectionSum_cons]
    rw [ih _ (fun a' b' h => hf _ _ (h.cons _)), ih _ (fun a' b' h => hf _ _ (h.cons _))]
  | swap a b l =>
    simp only [selectionSum_cons]
    have hh (v w : Bool) : selectionSum l (fun zs => f ((b,w)::(a,v)::zs)) =
        selectionSum l (fun zs => f ((a,v)::(b,w)::zs)) := by
      unfold selectionSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro zs _
      exact hf _ _ (List.Perm.swap _ _ _)
    rw [hh false false,hh true false,hh false true,hh true true]
    omega
  | trans p q ih ih' => exact (ih f hf).trans (ih' f hf)

theorem fold_product_perm {ps qs : List Poly} (hp : ps.Perm qs) (a : Poly) :
    PolyEq (ps.foldl mul a) (qs.foldl mul a) := by
  induction hp generalizing a with
  | nil => exact polyEq_refl _
  | cons p h ih => exact ih (mul a p)
  | swap p q ps =>
    simp only [List.foldl_cons]
    apply fold_mul_congr
    exact polyEq_trans (polyEq_mul_assoc a q p)
      (polyEq_trans (polyEq_mul (polyEq_refl a) (polyEq_mul_comm q p)) (polyEq_symm (polyEq_mul_assoc a p q)))
  | trans h h' ih ih' => exact polyEq_trans (ih a) (ih' a)

private theorem fold_assoc (ps : List Poly) (a b : Poly) :
    PolyEq (ps.foldl mul (mul a b)) (mul a (ps.foldl mul b)) := by
  induction ps generalizing b with
  | nil => exact polyEq_refl _
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact polyEq_trans (fold_mul_congr _ _ _ (polyEq_mul_assoc a b p)) (ih (mul b p))

theorem fold_product (u : Nat) (ps : List Poly) (a : Poly) (ha : WidthOK u a) :
    PolyEq (ps.foldl mul a) (mul a (product u ps)) := by
  have hu := polyEq_trans (polyEq_mul_comm a (scalar u 1)) (one_mul_equiv_of_width u a ha)
  exact polyEq_trans (fold_mul_congr ps _ _ (polyEq_symm hu)) (fold_assoc ps a (scalar u 1))

theorem product_flatten (u : Nat) (ps : List (List Poly)) (hp : ∀ p ∈ ps, ∀ q ∈ p, WidthOK u q) :
    PolyEq (product u ps.flatten) (product u (ps.map (product u))) := by
  have aux (a : Poly) (ha : WidthOK u a) : PolyEq (ps.flatten.foldl mul a) ((ps.map (product u)).foldl mul a) := by
    induction ps generalizing a with
    | nil => exact polyEq_refl _
    | cons p ps ih =>
      simp only [List.flatten_cons,List.foldl_append,List.map_cons,List.foldl_cons]
      have htail : ∀ r ∈ ps, ∀ q ∈ r, WidthOK u q := fun r hr q hq => hp r (by simp [hr]) q hq
      have hhead : ∀ q ∈ p, WidthOK u q := hp p (by simp)
      apply polyEq_trans (ih htail _ (width_fold_product u p a ha hhead))
      exact fold_mul_congr _ _ _ (fold_product u p a ha)
  exact aux _ (width_scalar u 1)

/-- Group a product by any covering, duplicate-free key domain, preserving
every occurrence and its full coefficient contribution. -/
theorem product_groupByKey (u : Nat) (key : α → Nat) (ks : List Nat)
    (xs : List α) (p : α → Poly) (hn : ks.Nodup)
    (hc : ∀ x ∈ xs, key x ∈ ks) (hw : ∀ x ∈ xs, WidthOK u (p x)) :
    PolyEq (product u (ks.map fun k => product u ((xs.filter fun x => key x == k).map p)))
      (product u (xs.map p)) := by
  let groups := ks.map fun k => (xs.filter fun x => key x == k).map p
  have hg : ∀ ps ∈ groups, ∀ q ∈ ps, WidthOK u q := by
    intro ps hp q hq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact hw x (List.mem_filter.mp hx).1
  have he : groups.flatten = (ks.flatMap fun k => xs.filter fun x => key x == k).map p := by
    unfold groups
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [List.flatMap_cons,List.map_append,ih]
  have hp : groups.flatten.Perm (xs.map p) :=
    he ▸ (groupByKey_perm_of_coverage key ks xs hn hc).map p
  change PolyEq (product u (groups.map (product u))) (product u (xs.map p))
  exact polyEq_trans (polyEq_symm (product_flatten u groups hg))
    (fold_product_perm hp (scalar u 1))

#print axioms product_groupByKey
#print axioms groupByKey_perm_of_coverage
#print axioms taggedMasks_words
#print axioms selectionSum_perm
#print axioms fold_product_perm
#print axioms product_flatten

/-- Global selection enumeration decomposes exactly, in order, over
concatenated occurrence blocks. -/
theorem taggedMasks_append (xs ys : List α) :
    taggedMasks (xs ++ ys) = (taggedMasks xs).flatMap fun a => (taggedMasks ys).map (a ++ ·) := by
  induction xs with
  | nil => simp [taggedMasks]
  | cons a as ih =>
    simp only [List.cons_append,taggedMasks,ih,List.flatMap_append,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem taggedMasks_flatten (groups : List (List α)) :
    taggedMasks groups.flatten = (choiceWords (groups.map taggedMasks)).map List.flatten := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,taggedMasks_append,ih,List.map_cons,choiceWords,List.map_flatMap,List.map_map,Function.comp_def]

theorem map_fst_eq_of_mem_taggedMasks (xs : List α) (zs : List (α × Bool)) (hz : zs ∈ taggedMasks xs) :
    zs.map Prod.fst = xs := by
  induction xs generalizing zs with
  | nil => simp [taggedMasks] at hz; simp [hz]
  | cons a as ih =>
    rcases List.mem_append.mp hz with hz | hz <;>
      obtain ⟨zs,ht,rfl⟩ := List.mem_map.mp hz <;> simp [ih zs ht]

#print axioms taggedMasks_append
#print axioms taggedMasks_flatten
#print axioms map_fst_eq_of_mem_taggedMasks

def bucketDomains (key : α → Nat) (ks : List Nat) (xs : List α) : List (List (List (α × Bool))) :=
  ks.map fun k => taggedMasks (xs.filter fun x => key x == k)

private theorem tagged_bucket_key (key : α → Nat) (k : Nat) (xs : List α) (zs : List (α × Bool))
    (hz : zs ∈ taggedMasks (xs.filter fun x => key x == k)) : ∀ z ∈ zs, key z.1 = k := by
  intro z hm
  have hh : z.1 ∈ zs.map Prod.fst := List.mem_map.mpr ⟨z,hm,rfl⟩
  rw [map_fst_eq_of_mem_taggedMasks _ _ hz] at hh
  exact beq_iff_eq.mp (List.mem_filter.mp hh).2

private theorem flatten_bucket_key (key : α → Nat) (ks : List Nat) (xs : List α) (bs : List (List (α × Bool)))
    (hb : bs ∈ choiceWords (bucketDomains key ks xs)) : ∀ z ∈ bs.flatten, key z.1 ∈ ks := by
  induction ks generalizing bs with
  | nil =>
    have he : bs = [] := by simpa [bucketDomains,choiceWords] using hb
    simp [he]
  | cons k ks ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hh := (mem_choiceWords_cons _ _ _ _).mp hb
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_cons.mpr (Or.inl (tagged_bucket_key key k xs b hh.1 z hz))
      · exact List.mem_cons.mpr (Or.inr (ih bs hh.2 z hz))

private theorem filter_all_eq (xs : List α) (p : α → Bool) (hp : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hp x (by simp),ih (fun y hy => hp y (by simp [hy]))]

private theorem filter_none_eq (xs : List α) (p : α → Bool) (hp : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hp x (by simp),ih (fun y hy => hp y (by simp [hy]))]

/-- Recover every row's exact ordered selection from the flattened tuple. -/
theorem filter_flatten_bucketChoices_eq (key : α → Nat) (ks : List Nat) (xs : List α) (bs : List (List (α × Bool)))
    (hn : ks.Nodup) (hb : bs ∈ choiceWords (bucketDomains key ks xs)) :
    ks.map (fun k => bs.flatten.filter fun z => key z.1 == k) = bs := by
  induction ks generalizing bs with
  | nil => simpa [bucketDomains,choiceWords] using (show bs = [] from by simpa [bucketDomains,choiceWords] using hb).symm
  | cons k ks ih =>
    have hn' := List.nodup_cons.mp hn
    cases bs with
    | nil => simp [bucketDomains,choiceWords] at hb
    | cons b bs =>
      have hh := (mem_choiceWords_cons _ _ _ _).mp hb
      have hkeys := tagged_bucket_key key k xs b hh.1
      have hhead : b.filter (fun z => key z.1 == k) = b := filter_all_eq _ _ (fun z hz => by simp [hkeys z hz])
      have htail : bs.flatten.filter (fun z => key z.1 == k) = [] := by
        apply filter_none_eq
        intro z hz
        have hmem := flatten_bucket_key key ks xs bs hh.2 z hz
        have he : key z.1 ≠ k := fun he => hn'.1 (he ▸ hmem)
        simp [he]
      simp only [List.map_cons,List.flatten_cons,List.filter_append,hhead,htail,List.append_nil]
      congr 1
      calc
        _ = ks.map (fun j => bs.flatten.filter fun z => key z.1 == j) := by
          apply List.map_congr_left
          intro j hj
          have he : b.filter (fun z => key z.1 == j) = [] := by
            apply filter_none_eq
            intro z hz
            have hne : k ≠ j := fun he => hn'.1 (he ▸ hj)
            simp [hkeys z hz,hne]
          rw [he,List.nil_append]
        _ = bs := ih bs hn'.2 hh.2

#print axioms filter_flatten_bucketChoices_eq


end GIR.Counting.MarkedExpansion
