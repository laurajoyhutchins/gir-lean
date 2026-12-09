import GIR.Algebra.OwnershipInterpretation
import GIR.Algebra.PolynomialSupportCore

namespace GIR.Algebra

/-- Cardinality of the bounded ownership key universe. -/
abbrev ownerSlots (c a : Nat) := (c+1)*(c+2)^a

/-- Enumerate the exact finite key universe in canonical mixed-radix order. -/
def ownerKeys (c a : Nat) : List Exponent :=
  (List.range (OwnershipQuotient.cells c a)).map (OwnershipQuotient.decode c a)

theorem ownerKeys_length (c a : Nat) :
    (ownerKeys c a).length = (c+1)*(c+2)^a := by
  simp [ownerKeys, OwnershipQuotient.cells_formula]

theorem ownerKeys_mem_iff (c a : Nat) (k : Exponent) :
    k ∈ ownerKeys c a ↔ OwnershipQuotient.project c a k = some k := by
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact OwnershipQuotient.decode_valid c a i (List.mem_range.mp hi)
  · intro hk
    exact List.mem_map.mpr ⟨OwnershipQuotient.index c a k,
      List.mem_range.mpr (OwnershipQuotient.project_index_lt c a k k hk),
      OwnershipQuotient.decode_index c a k hk⟩

theorem ownerKey_mem (c a : Nat) (e k : Exponent)
    (h : OwnershipQuotient.project c a e = some k) : k ∈ ownerKeys c a :=
  (ownerKeys_mem_iff c a k).2 (OwnershipQuotient.project_idem c a e k h)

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

#print axioms ownerKeys_mem_iff
#print axioms ownerStorage_interpretation
#print axioms ownerStorage_length
end GIR.Algebra
