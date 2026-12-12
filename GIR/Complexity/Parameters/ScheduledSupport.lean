import GIR.Complexity.Polynomial.PolynomialSupportBounds
import GIR.Counting.DegreeAccounting
import GIR.Complexity.Enumeration.EnumerationAccounting
import GIR.Geography.Certification

/-! Mathematical dimensions of admitted scheduled contractions.
Support, coordinate width and enumeration cardinality are independent
of any representation, compiler or instruction trace. -/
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
  scheme_contract_physical_support _ _ _ _ (scheduledPrepared_schemeValid a b g n f ha hab hg hv)
    eta gamma axis mask haxis hm

#print axioms degreeBounds_keysWithin_core
#print axioms scheme_contract_physical_support
#print axioms scheduled_contract_physical_support
/-- A zero-safe upper exponent; evaluated only as a mathematical bound. -/
def upperExponent (x : Nat) : Nat := x.log2+1

theorem le_two_pow_upperExponent (x : Nat) : x ≤ 2^(upperExponent x) := by
  by_cases hx : x = 0
  · subst x; simp [upperExponent]
  · exact Nat.le_of_lt ((Nat.log2_lt hx).mp (Nat.lt_succ_self _))

theorem upperExponent_le_of_le_pow (x B : Nat) (h : x ≤ 2^B) :
    upperExponent x ≤ B+1 := by
  by_cases hx : x = 0
  · subst x; simp [upperExponent]
  · have hpos := Nat.two_pow_pos B
    have hlt : x < 2^(B+1) := by rw [Nat.pow_succ]; omega
    have hlog := (Nat.log2_lt hx).mpr hlt
    unfold upperExponent
    omega

/- The scheduled dimensions retain their existing declaration names;
these are the original definitions, not aliases or compatibility shims.
Both consumer representations import this mathematical module. -/
namespace ScheduledBatchVolume

def supportBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  (s.width*scheduledCap a b g n+1)^s.width

def coordinateWidth (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  upperExponent ((preparedView (scheduledPrepared a b g n f)).width*scheduledCap a b g n)+1

def batchCount (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  ((s.domains.map List.length).prod)^2 *
    maskLeafCount s.incidences.length (scheduledCap a b g n) * s.width

end ScheduledBatchVolume

#print axioms le_two_pow_upperExponent
#print axioms upperExponent_le_of_le_pow
end GIR.Complexity
