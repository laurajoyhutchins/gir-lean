import GIR.Results.ExactLeaf

/-! A narrower direct branch with an unchanged schedule threshold.
This candidate is separate from the canonical machine and its cost proof. -/
namespace GIR.Geography
open GIR.Scheme GIR.Algebra GIR.RobustRetrieval

/-- Direct schemes are functionally valid at every positive width, without
a padding-threshold hypothesis. Balance belongs to the resource contract,
not the functional counting contract. -/
theorem direct_scheme_valid (g k n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hk : 0 < k)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    SchemeValid (preparedView (directPrepared g k n f)) n 0 f := by
  let p := directPrepared g k n f
  have hf := direct_finite_locality g k n f (by omega) hv
  have hs := Bool.and_eq_true_iff.mp (direct_support g k n f)
  have hd : ∀ eta ∈ adviceVectors (preparedView p).domains, eta = [] := by
    intro eta he
    simpa [p, preparedView, direct_domains_empty, adviceVectors] using he
  change SchemeValid (preparedView p) n 0 f
  refine
    { width_pos := ?_
      colors_pos := ?_
      dimensions := hf.lengths
      addresses := hf.addresses
      incidenceCoverage := ?_
      endpoints := hf.endpoints
      termIndices := hf.terms
      markers := ?_
      twoLocal := ?_
      degreeBudget := ?_
      exactDecode := ?_
      localCheckCongr := ?_
      adviceNodup := prepared_advice_nodup p
      adviceUnique := concrete_full_advice_unique p
      splitExistsUnique := ?_
      splitSound := ?_ }
  · change 0 < 2*k
    omega
  · change 0 < g
    omega
  · change (p.incidences.map signedIncidence).Perm (signedFormula f)
    rw [show p = directPrepared g k n f from rfl, direct_signed_exact]
  · intro i hi t ht
    have hc := List.all_eq_true.mp hs.1 i hi
    have hc' := List.all_eq_true.mp hc t ht
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc').1, hf.markers i hi t ht⟩
  · intro i hi t ht axis haxis
    have hc := List.all_eq_true.mp hs.1 i hi
    have hc' := List.all_eq_true.mp hc t ht
    have hc'' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc').2 axis
      (List.mem_range.mpr haxis)
    rcases Bool.or_eq_true_iff.mp hc'' with hl | hr
    · exact Or.inl (beq_iff_eq.mp hl)
    · exact Or.inr (beq_iff_eq.mp hr)
  · exact of_decide_eq_true hs.2
  · intro x i hi axis _
    exact direct_recover g k n f i hi axis x
  · intro eta gamma axis color x y _ _ _
    simp [p, preparedView, direct_checks]
  · intro x axis _ eta _ he
    obtain ⟨gamma,hga,hc⟩ := concrete_split_exists p axis x eta he
    refine ⟨gamma,hga,hc,?_⟩
    intro other ho _
    exact (hd other ho).trans (hd gamma hga).symm
  · intro x axis _ eta gamma he _ _
    rw [hd eta he]
    rfl

#print axioms direct_scheme_valid
end GIR.Geography

namespace GIR.Counting
open GIR.Geography GIR.RobustRetrieval

/-- Exactness of the existing direct executable, independently of the
large-branch schedule and its padding threshold. -/
theorem countGeographicDirect_eq_some_oracle (g k n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hk : 0 < k)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    countGeographicDirect g k n f = some (oracle n f) := by
  have he := countWithScheme_eq_modelCount _ n 0 f (direct_scheme_valid g k n f hg hk hv)
  have hz : countPrepared (directPrepared g k n f) 0 = (oracle n f : Int) := by
    simpa only [countPrepared, modelCount_eq_oracle] using he
  simp [countGeographicDirect,hg,hk,hv,direct_support,hz]

/-- Positive direct widths are interchangeable, including graph refusal. -/
theorem countGeographicDirect_width_invariant (g k l n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hk : 0 < k) (hl : 0 < l) :
    countGeographicDirect g k n f = countGeographicDirect g l n f := by
  by_cases hv : validGraph n (f.map (List.map Prod.fst)) = true
  · rw [countGeographicDirect_eq_some_oracle g k n f hg hk hv,
      countGeographicDirect_eq_some_oracle g l n f hg hl hv]
  · simp [countGeographicDirect,hg,hk,hl,hv]

/-- Candidate drop-in entry point. Only direct preparation width changes:
the original parameter gate, threshold, color count, cap, graph gate,
counting engine and admitted large branch are unchanged. -/
def countGeographicScheduledNarrow (a b g n : Nat) (f : GIR.CNF.Formula) : Option Nat :=
  if !(0 < a && 2*a < b && 2 ≤ g) then none else
    let k := universalK (4*b)
    if n < paddingThreshold g k then countGeographicDirect g 1 n f
    else countGeographicAdmitted a b g n f

/-- Equality of the entire Option-valued computation, not just successful
counts: parameter and graph refusals are preserved. -/
theorem countGeographicScheduledNarrow_eq (a b g n : Nat) (f : GIR.CNF.Formula) :
    countGeographicScheduledNarrow a b g n f = countGeographicScheduled a b g n f := by
  by_cases ha : 0 < a
  · by_cases hab : 2*a < b
    · by_cases hg : 2 ≤ g
      · have hk := scheduled_k_pos b (by omega)
        by_cases hs : n < paddingThreshold g (universalK (4*b))
        · simp only [countGeographicScheduledNarrow,countGeographicScheduled,ha,hab,hg,
            decide_true, Bool.and_true, Bool.not_true, if_false,hs,if_true]
          exact countGeographicDirect_width_invariant g 1 (universalK (4*b)) n f hg (by decide) hk
        · simp [countGeographicScheduledNarrow,countGeographicScheduled,ha,hab,hg,hs]
      · simp [countGeographicScheduledNarrow,countGeographicScheduled,ha,hab,hg]
    · simp [countGeographicScheduledNarrow,countGeographicScheduled,ha,hab]
  · simp [countGeographicScheduledNarrow,countGeographicScheduled,ha]

theorem countGeographicScheduledNarrow_eq_some_oracle (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    countGeographicScheduledNarrow a b g n f = some (oracle n f) := by
  rw [countGeographicScheduledNarrow_eq]
  exact countGeographicScheduled_eq_some_oracle a b g n f ha hab hg hv

#print axioms countGeographicDirect_eq_some_oracle
#print axioms countGeographicDirect_width_invariant
#print axioms countGeographicScheduledNarrow_eq
#print axioms countGeographicScheduledNarrow_eq_some_oracle

-- Compare only small explicit direct widths. Evaluating the universal
-- threshold is deliberately not part of these tiny regression tests.
#eval do
  let cases : List (Nat × GIR.CNF.Formula × Option Nat) :=
    [(0,[],some 1),(0,[[]],some 0),(3,[],some 8),
     (3,[[(0,true),(1,false)]],some 6),
     (1,[[(0,true)],[(0,false)]],some 0),
     (1,[[(0,true),(0,false)]],none),(1,[[(1,true)]],none)]
  for (n,f,expected) in cases do
    for k in [1,2,3,5] do
      if countGeographicDirect 2 k n f != expected then
        throw (IO.userError "direct width regression")
  IO.println "28 direct-width/refusal regression fixtures passed"

end GIR.Counting
