import GIR.Algebra.OwnershipQuotient

namespace GIR.Algebra

/-- Cardinality of the bounded ownership key universe. -/
abbrev ownerSlots (c a : Nat) := (c+1)*(c+2)^a

/-- Exact finite universe of projected ownership keys. -/
def ownerKeys (c : Nat) : Nat → List Exponent
  | 0 => (List.range (c+1)).map (fun d => [d])
  | a+1 => (List.range (c+2)).flatMap (fun d => (ownerKeys c a).map (d :: ·))

private theorem sum_const_map (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem ownerKeys_length (c a : Nat) :
    (ownerKeys c a).length = (c+1)*(c+2)^a := by
  induction a with
  | zero => simp [ownerKeys]
  | succ a ih =>
    simp only [ownerKeys, List.length_flatMap, List.length_map, sum_const_map,
      List.length_range, ih, Nat.pow_succ]
    ac_rfl

theorem ownerKey_mem (c a : Nat) (e k : Exponent) (h : ownerKey c a e = some k) :
    k ∈ ownerKeys c a := by
  induction a generalizing e k with
  | zero =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons d ds =>
      by_cases hd : d ≤ c <;> simp [ownerKey,hd] at h
      subst k
      exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩
  | succ a ih =>
    cases e with
    | nil => simp [ownerKey] at h
    | cons d ds =>
      cases ht : ownerKey c a ds with
      | none => simp [ownerKey,ht] at h
      | some t =>
        simp [ownerKey,ht] at h
        subst k
        apply List.mem_flatMap.mpr
        refine ⟨min (c+1) d,List.mem_range.mpr (by omega),?_⟩
        exact List.mem_map.mpr ⟨t,ih ds t ht,rfl⟩

/-- All stored keys are legal and unique, even before the final observation. -/
def OwnerStorage (c a : Nat) (p : Poly) : Prop :=
  (p.map Prod.fst).Nodup ∧ ∀ t ∈ p, t.1 ∈ ownerKeys c a

private theorem insert_keys_subset (e : Exponent) (v : Int) (p : Poly) :
    ∀ k ∈ (insertTerm e v p).map Prod.fst, k = e ∨ k ∈ p.map Prod.fst := by
  induction p with
  | nil => by_cases hv : v = 0 <;> simp [insertTerm,hv]
  | cons t p ih =>
    rcases t with ⟨f,z⟩
    by_cases he : e = f
    · subst f
      by_cases hz : v+z = 0 <;> simp only [insertTerm,beq_self_eq_true,ite_true,beq_iff_eq,hz,ite_false,List.map_cons,List.mem_cons]
      · intro k hk; exact Or.inr (Or.inr hk)
      · intro k hk
        rcases hk with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hk)
    · simp only [insertTerm,beq_iff_eq,he,ite_false,List.map_cons,List.mem_cons]
      intro k hk
      rcases hk with rfl | hk
      · exact Or.inr (Or.inl rfl)
      · rcases ih k hk with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

private theorem insert_nodup (e : Exponent) (v : Int) (p : Poly)
    (h : (p.map Prod.fst).Nodup) : ((insertTerm e v p).map Prod.fst).Nodup := by
  induction p with
  | nil => by_cases hv : v = 0 <;> simp [insertTerm,hv]
  | cons t p ih =>
    rcases t with ⟨f,z⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : e = f
    · subst f
      by_cases hz : v+z = 0 <;> simp [insertTerm,hz,h]
    · simp only [insertTerm,beq_iff_eq,he,ite_false,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih h.2⟩
      intro hf
      rcases insert_keys_subset e v p f hf with hfe | hf
      · exact he hfe.symm
      · exact h.1 hf

theorem ownerStorage_insert {c a : Nat} (e : Exponent) (v : Int) (p : Poly)
    (he : e ∈ ownerKeys c a) (hp : OwnerStorage c a p) : OwnerStorage c a (insertTerm e v p) := by
  refine ⟨insert_nodup e v p hp.1,?_⟩
  intro t ht
  have hk := insert_keys_subset e v p t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rcases hk with h | h
  · simpa [h] using he
  · obtain ⟨q,hq,heq⟩ := List.mem_map.mp h
    rw [← heq]
    exact hp.2 q hq

private theorem storage_zero (c a : Nat) : OwnerStorage c a [] := by
  simp [OwnerStorage]

private theorem storage_quotientInsert {c a : Nat} (e : Exponent) (v : Int) (p : Poly)
    (hp : OwnerStorage c a p) : OwnerStorage c a (quotientInsert c a e v p) := by
  cases h : ownerKey c a e with
  | none => simpa [quotientInsert,h] using hp
  | some k => simpa [quotientInsert,h] using ownerStorage_insert k v p (ownerKey_mem c a e k h) hp

private theorem storage_add {c a : Nat} (p q : Poly) (hp : OwnerStorage c a p)
    (hq : OwnerStorage c a q) : OwnerStorage c a (add p q) := by
  unfold add
  induction q generalizing p with
  | nil => exact hp
  | cons t q ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact ownerStorage_insert t.1 t.2 p (hq.2 t (by simp)) hp
    · refine ⟨?_,fun z hz => hq.2 z (by simp [hz])⟩
      exact (List.nodup_cons.mp hq.1).2

private theorem storage_neg {c a : Nat} (p : Poly) (hp : OwnerStorage c a p) :
    OwnerStorage c a (neg p) := by
  refine ⟨?_,?_⟩
  · simpa [neg,List.map_map,Function.comp_def] using hp.1
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact hp.2 z hz

private theorem storage_fold {c a : Nat} (xs : List α) (f : Poly → α → Poly)
    (h : ∀ p x, OwnerStorage c a p → OwnerStorage c a (f p x)) (p : Poly)
    (hp : OwnerStorage c a p) : OwnerStorage c a (xs.foldl f p) := by
  induction xs generalizing p with
  | nil => exact hp
  | cons x xs ih => exact ih _ (h p x hp)

private theorem storage_mul (c a : Nat) (p q : Poly) : OwnerStorage c a (quotientMul c a p q) := by
  unfold quotientMul
  apply storage_fold
  · intro acc t ht
    apply storage_fold
    · intro b z hb
      exact storage_quotientInsert _ _ _ hb
    · exact ht
  · exact storage_zero c a

theorem ownerStorage_interpretation (c a : Nat) :
    Interpretation sparseAlgebra (ownerAlgebra c a) (fun _ p => OwnerStorage c a p) := by
  constructor
  · exact storage_zero c a
  · intro w z; exact storage_quotientInsert _ _ _ (storage_zero c a)
  · intro e z p q hp; exact storage_quotientInsert e z q hp
  · intro p q r s hp hr; exact storage_add q s hp hr
  · intro p q hp; exact storage_neg q hp
  · intro p q r s hp hr; exact storage_mul c a q s

theorem ownerStorage_length {c a : Nat} {p : Poly} (h : OwnerStorage c a p) :
    p.length ≤ (c+1)*(c+2)^a := by
  have hs : p.map Prod.fst ⊆ ownerKeys c a := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    exact h.2 t ht
  have hb := h.1.length_le_of_subset hs
  simpa [ownerKeys_length] using hb

#print axioms ownerStorage_interpretation
#print axioms ownerStorage_length
end GIR.Algebra
