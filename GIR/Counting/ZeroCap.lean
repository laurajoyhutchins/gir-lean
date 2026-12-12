import GIR.Counting.AdviceEnumeration
import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration
import GIR.Foundations.FiniteSums

/-! Zero-cap ownership boundary. The scalar counter uses these facts directly. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

/-- A nonempty exponent of total degree zero has owner zero. -/
theorem zero_degree_owner (e : Exponent) (he : 0 < e.length)
    (hd : e.sum ≤ 0) : owner 0 e = some 0 := by
  cases e with
  | nil => simp at he
  | cons d ds =>
    have hz : d = 0 := by
      simp only [List.sum_cons] at hd
      omega
    rw [owner_eq_firstEligibleAxisFrom]
    simp [firstEligibleAxisFrom,hz]

/-- Zero cap determines the entire ownership observation, not only later-axis
vanishing. Both scalar replacement and axis pruning use this statement. -/
theorem zeroCap_ownedSum {w a lo : Nat} {p : Poly}
    (hw : 0 < w) (hd : DegreeBounds w a 0 lo p) :
    ownedSum 0 a p = if a = 0 then atOne p else 0 := by
  have hz : ∀ t ∈ p, owner 0 t.1 = some 0 := by
    intro t ht
    have hb := hd t ht
    exact zero_degree_owner t.1 (by simpa [hb.1] using hw) hb.2.1
  unfold ownedSum
  by_cases ha : a = 0
  · subst a
    have hf : p.filter (fun (e,_) => owner 0 e == some 0) = p := by
      apply List.filter_eq_self.mpr
      intro t ht
      simp [hz t ht]
    rw [hf]
    rfl
  · have hf : p.filter (fun (e,_) => owner 0 e == some a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have hne : (0 : Nat) ≠ a := Ne.symm ha
      simp [hz t ht,hne]
    simp [hf,ha]

/-- Every contraction at a later axis vanishes under the existing
zero-cap scheme contract, regardless of the enumerated advice pair. -/
theorem schemeContract_zero_cap_later_axis (s : Scheme I H)
    (h : SchemeValid s n 0 f) (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hpos : 0 < axis)
    (hm : m.length = s.incidences.length) :
    schemeContract s eta gamma axis 0 m = 0 := by
  have hd := schemeContractProduct_degreeBounds_of_valid s h eta gamma axis m ha hm
  have hz := zeroCap_ownedSum h.width_pos (show DegreeBounds s.width axis 0 (weight m) _ from by
    simpa using hd)
  simpa [schemeContract_unfold, ownedSum, show axis ≠ 0 by omega] using hz

#print axioms zero_degree_owner
#print axioms zeroCap_ownedSum
#print axioms schemeContract_zero_cap_later_axis
end GIR.Counting
