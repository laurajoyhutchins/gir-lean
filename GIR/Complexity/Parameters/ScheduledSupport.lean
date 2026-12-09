import GIR.Complexity.Polynomial.PolynomialSupportBounds
import GIR.Counting.DegreeAccounting
import GIR.Geography.Certification

/-! Physical support of each admitted scheduled contraction. This is a
source-polynomial size bound, not an instruction trace or a generator cost. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval

private theorem coord_le_sum (e : Exponent) (i : Nat) (hi : i ∈ e) : i ≤ e.sum := by
  induction e with
  | nil => simp at hi
  | cons j es ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · simp
    · have h := ih hi
      simp only [List.sum_cons]
      omega

/-- A total-degree bound implies the rectangular key bound. -/
theorem degreeBounds_keysWithin_core {u axis D lo : Nat} {p : Poly}
    (h : DegreeBounds u axis D lo p) : KeysWithin (BoundedKey u D) p := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  have hh := h t ht
  exact ⟨hh.1,fun j hj => Nat.le_trans (coord_le_sum t.1 j hj) hh.2.1⟩

theorem scheme_contract_physical_support (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (hs : SchemeValid s n cap f) (eta gamma : H) (axis : Nat) (mask : Mask)
    (ha : axis < s.width) (hm : mask.length = s.incidences.length) :
    let p := product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip mask))
    KeysWithin (BoundedKey s.width (s.width*cap)) p ∧
      (keys p).Nodup ∧ p.length ≤ (s.width*cap+1)^s.width := by
  dsimp only
  have hk := degreeBounds_keysWithin_core (schemeContractProduct_degreeBounds_of_valid s hs eta gamma axis mask ha hm)
  have hn := product_keys_nodup s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip mask))
  exact ⟨hk,hn,bounded_support_length_core _ _ _ hn hk⟩

theorem scheduled_contract_physical_support (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : Hints) (axis : Nat) (mask : Mask)
    (haxis : axis < (preparedView (scheduledPrepared a b g n f)).width)
    (hm : mask.length = (preparedView (scheduledPrepared a b g n f)).incidences.length) :
    let s := preparedView (scheduledPrepared a b g n f)
    let cap := scheduledCap a b g n
    let p := product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip mask))
    KeysWithin (BoundedKey s.width (s.width*cap)) p ∧
      (keys p).Nodup ∧ p.length ≤ (s.width*cap+1)^s.width :=
  scheme_contract_physical_support _ _ _ _ (scheduled_scheme_valid a b g n f ha hab hg hv)
    eta gamma axis mask haxis hm

#print axioms degreeBounds_keysWithin_core
#print axioms scheme_contract_physical_support
#print axioms scheduled_contract_physical_support
end GIR.Complexity
