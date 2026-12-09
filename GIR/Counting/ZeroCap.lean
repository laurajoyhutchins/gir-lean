import GIR.Counting.CoefficientSum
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

/-- Every contraction at a later axis vanishes under the existing
zero-cap scheme contract, regardless of the enumerated advice pair. -/
theorem schemeContract_zero_cap_later_axis (s : Scheme I H)
    (h : SchemeValid s n 0 f) (eta gamma : H) (axis : Nat) (m : Mask)
    (ha : axis < s.width) (hpos : 0 < axis)
    (hm : m.length = s.incidences.length) :
    schemeContract s eta gamma axis 0 m = 0 := by
  have hd := schemeContractProduct_degreeBounds_of_valid s h eta gamma axis m ha hm
  unfold schemeContract
  dsimp only
  have hz : ∀ t ∈ product s.width ((List.range s.colors).map fun c =>
      schemeClusterSum s eta gamma axis c (s.incidences.zip m)),
      owner 0 t.1 = some 0 := by
    intro t ht
    have hb := hd t ht
    exact zero_degree_owner t.1 (by simpa [hb.1] using h.width_pos) (by simpa using hb.2.1)
  have hf : (product s.width ((List.range s.colors).map fun c =>
      schemeClusterSum s eta gamma axis c (s.incidences.zip m))).filter
      (fun (e,_) => owner 0 e == some axis) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have hne : (0 : Nat) ≠ axis := by omega
    simp [hz t ht,hne]
  rw [hf]
  rfl

private theorem foldl_later_axes (g : Nat → Int → Int) (xs : List Nat)
    (h : ∀ a ∈ xs, ∀ z, g a z = z) (z : Int) :
    xs.foldl (fun acc a => g a acc) z = z := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih (fun a ha => h a (by simp [ha])) z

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
  rw [foldChoices_from_empty,foldChoices_from_empty]
  apply congrArg (fun g : Int → List Int → Int => (adviceVectors s.domains).foldl g 0)
  funext z etaFlat
  let step := fun axis sum =>
    foldChoices (fun gammaFlat sum =>
      foldMasks (fun mask sum => sum + schemeContract s (s.unpack etaFlat)
        (s.unpack gammaFlat) axis 0 mask) s.incidences.length 0 [] sum)
        s.domains [] sum
  change step 0 z = (List.range s.width).foldl (fun acc a => step a acc) z
  cases hw : List.range s.width with
  | nil =>
    have hl := congrArg List.length hw
    simp at hl
    omega
  | cons a xs =>
    have hhead : a = 0 := by
      cases hwidth : s.width with
      | zero => omega
      | succ w =>
        have hh : (List.range s.width).head? = some 0 := by
          rw [hwidth]
          simp [List.range_succ]
        rw [hw] at hh
        simpa using hh
    subst a
    simp only [List.foldl_cons]
    symm
    apply foldl_later_axes step xs _ (step 0 z)
    intro a ha acc
    have hm : a ∈ List.range s.width := by rw [hw]; exact List.mem_cons_of_mem _ ha
    have hn : a ≠ 0 := by
      have hnd : (0 :: xs).Nodup := hw ▸ List.nodup_range
      intro he
      subst a
      exact (List.nodup_cons.mp hnd).1 ha
    exact haxis etaFlat a (List.mem_range.mp hm) (by omega) acc

#print axioms zero_degree_owner
#print axioms schemeContract_zero_cap_later_axis
#print axioms countWithSchemeZeroCap_eq
end GIR.Counting
