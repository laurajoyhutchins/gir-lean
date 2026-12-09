import GIR.Algebra.OwnershipInterpretation
import GIR.Foundations.FiniteSums
import GIR.Algebra.PolynomialSupportCore

namespace GIR.Algebra

/-- Cardinality of the bounded ownership key universe. -/
abbrev ownerSlots (c a : Nat) := (c+1)*(c+2)^a

/-- Exact finite universe of projected ownership keys. -/
def ownerKeys (c : Nat) : Nat → List Exponent
  | 0 => (List.range (c+1)).map (fun d => [d])
  | a+1 => (List.range (c+2)).flatMap (fun d => (ownerKeys c a).map (d :: ·))

theorem ownerKeys_length (c a : Nat) :
    (ownerKeys c a).length = (c+1)*(c+2)^a := by
  induction a with
  | zero => simp [ownerKeys]
  | succ a ih =>
    simp only [ownerKeys, List.length_flatMap, List.length_map, GIR.FiniteSums.sum_const_nat,
      List.length_range, ih, Nat.pow_succ]
    ac_rfl

theorem ownerKey_mem (c a : Nat) (e k : Exponent) (h : GIR.Algebra.OwnershipQuotient.project c a e = some k) :
    k ∈ ownerKeys c a := by
  induction a generalizing e k with
  | zero =>
    cases e with
    | nil => simp [GIR.Algebra.OwnershipQuotient.project] at h
    | cons d ds =>
      by_cases hd : d ≤ c <;> simp [GIR.Algebra.OwnershipQuotient.project,hd] at h
      subst k
      exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩
  | succ a ih =>
    cases e with
    | nil => simp [GIR.Algebra.OwnershipQuotient.project] at h
    | cons d ds =>
      cases ht : GIR.Algebra.OwnershipQuotient.project c a ds with
      | none => simp [GIR.Algebra.OwnershipQuotient.project,ht] at h
      | some t =>
        simp [GIR.Algebra.OwnershipQuotient.project,ht] at h
        subst k
        apply List.mem_flatMap.mpr
        refine ⟨min (c+1) d,List.mem_range.mpr (by omega),?_⟩
        exact List.mem_map.mpr ⟨t,ih ds t ht,rfl⟩

/-- All stored keys are legal and unique, even before the final observation. -/
def OwnerStorage (c a : Nat) (p : Poly) : Prop :=
  (p.map Prod.fst).Nodup ∧ ∀ t ∈ p, t.1 ∈ ownerKeys c a

theorem ownerStorage_insert {c a : Nat} (e : Exponent) (v : Int) (p : Poly)
    (he : e ∈ ownerKeys c a) (hp : OwnerStorage c a p) : OwnerStorage c a (insertTerm e v p) := by
  refine ⟨keys_insert_nodup e v p hp.1, ?_⟩
  have hwithin : KeysWithin (fun k => k ∈ ownerKeys c a) p := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    exact hp.2 t ht
  intro t ht
  exact keysWithin_insert (fun k => k ∈ ownerKeys c a) e v p he hwithin t.1
    (List.mem_map.mpr ⟨t,ht,rfl⟩)

private theorem storage_zero (c a : Nat) : OwnerStorage c a [] := by
  simp [OwnerStorage]

private theorem storage_quotientInsert {c a : Nat} (e : Exponent) (v : Int) (p : Poly)
    (hp : OwnerStorage c a p) : OwnerStorage c a (quotientInsert c a e v p) := by
  cases h : GIR.Algebra.OwnershipQuotient.project c a e with
  | none => simpa [quotientInsert,h] using hp
  | some k => simpa [quotientInsert,h] using ownerStorage_insert k v p (ownerKey_mem c a e k h) hp

private theorem storage_add {c a : Nat} (p q : Poly) (hp : OwnerStorage c a p)
    (hq : OwnerStorage c a q) : OwnerStorage c a (add p q) := by
  exact GIR.foldl_preserves (OwnerStorage c a)
    (fun acc t => insertTerm t.1 t.2 acc) q p hp
    (fun acc t ht ha => ownerStorage_insert t.1 t.2 acc (hq.2 t ht) ha)

private theorem storage_neg {c a : Nat} (p : Poly) (hp : OwnerStorage c a p) :
    OwnerStorage c a (neg p) := by
  refine ⟨?_,?_⟩
  · simpa [neg,List.map_map,Function.comp_def] using hp.1
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact hp.2 z hz

private theorem storage_mul (c a : Nat) (p q : Poly) : OwnerStorage c a (quotientMul c a p q) :=
  productRows_preserves (quotientInsert c a) (OwnerStorage c a) p q []
    (storage_zero c a) (fun t _ u _ b hb =>
      storage_quotientInsert _ _ _ hb)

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
