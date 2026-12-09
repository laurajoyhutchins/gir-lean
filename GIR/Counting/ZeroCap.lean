import GIR.Counting.AdviceEnumeration
import GIR.Counting.DegreeAccounting
import GIR.Counting.MaskEnumeration
import GIR.Foundations.FiniteSums

/-! Zero-cap axis pruning. The existing admission and counting engine
remain unchanged; this is an independently checkable refinement. -/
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
  simpa [schemeContract, ownedSum, show axis ≠ 0 by omega] using hz

/-- Keep the same full/split advice and bounded mask folds; visit only
axis zero. For a valid zero-cap scheme the mask fold has a single leaf. -/
def countWithSchemeZeroCap (s : Scheme I H) : Int :=
  foldChoices (fun etaFlat sum =>
    foldChoices (fun gammaFlat sum =>
      foldMasks (fun mask sum => sum + schemeContract s (s.unpack etaFlat)
        (s.unpack gammaFlat) 0 0 mask) s.incidences.length 0 [] sum)
      s.domains [] sum) s.domains [] 0

/-- The optimized function is equal to the existing counter on precisely
the existing zero-cap validity domain. No oracle is called at runtime. -/
theorem countWithSchemeZeroCap_eq (s : Scheme I H) (n : Nat)
    (f : GIR.CNF.Formula) (h : SchemeValid s n 0 f) :
    countWithSchemeZeroCap s = countWithScheme s 0 := by
  unfold countWithSchemeZeroCap countWithScheme
  dsimp only
  have haxis (etaFlat : List Int) (axis : Nat) (ha : axis < s.width)
      (hpos : 0 < axis) (z : Int) :
      foldChoices (fun gammaFlat sum =>
        foldMasks (fun mask sum => sum + schemeContract s (s.unpack etaFlat)
          (s.unpack gammaFlat) axis 0 mask) s.incidences.length 0 [] sum)
        s.domains [] z = z := by
    rw [foldChoices_from_empty]
    induction (adviceVectors s.domains) generalizing z with
    | nil => rfl
    | cons gamma xs ih =>
      simp only [List.foldl_cons]
      rw [foldMasks_eq_boundedWeightMasks_sum]
      have hz : ((boundedWeightMasks s.incidences.length 0).map fun m =>
        schemeContract s (s.unpack etaFlat) (s.unpack gamma) axis 0 m).sum = 0 := by
        have he : (boundedWeightMasks s.incidences.length 0).map (fun m =>
            schemeContract s (s.unpack etaFlat) (s.unpack gamma) axis 0 m) =
            (boundedWeightMasks s.incidences.length 0).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left
          intro m hm
          exact schemeContract_zero_cap_later_axis s h _ _ axis m ha hpos
            ((boundedWeightMasks_mem_iff _ _ _).mp hm).1
        rw [he]
        exact GIR.FiniteSums.sum_map_zero _
      rw [hz,Int.add_zero]
      exact ih z
  apply congrArg (fun g : List Int → Int → Int => foldChoices g s.domains [] 0)
  funext etaFlat z
  let step := fun axis sum =>
    foldChoices (fun gammaFlat sum =>
      foldMasks (fun mask sum => sum + schemeContract s (s.unpack etaFlat)
        (s.unpack gammaFlat) axis 0 mask) s.incidences.length 0 [] sum)
        s.domains [] sum
  change step 0 z = (List.range s.width).foldl (fun acc a => step a acc) z
  have hf (w : Nat) (hw : w < s.width) :
      (List.range (w+1)).foldl (fun acc a => step a acc) z = step 0 z := by
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [List.range_succ,List.foldl_append,ih (by omega)]
      simp only [List.foldl_cons,List.foldl_nil]
      exact haxis etaFlat (w+1) hw (by omega) (step 0 z)
  have hw := h.width_pos
  cases he : s.width with
  | zero => omega
  | succ w =>
    symm
    exact hf w (by omega)

#print axioms zero_degree_owner
#print axioms zeroCap_ownedSum
#print axioms schemeContract_zero_cap_later_axis
#print axioms countWithSchemeZeroCap_eq
end GIR.Counting
