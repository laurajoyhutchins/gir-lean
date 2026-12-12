import GIR.Geography.FiniteLocality
import GIR.Geography.SplitAdviceSoundness
import GIR.Geography.AdviceMultiplicity
import GIR.Geography.SignedIncidence

open GIR.Scheme

/-! Certification of the actual scheduled prepared view against the
complete abstract functional contract. -/
namespace GIR.Geography
open GIR.RobustRetrieval

set_option maxHeartbeats 2000000 in
/-- All sixteen functional obligations are proved about the same
executable scheduled scheme, including the exact enumerated advice fibres
and the permutation of signed incidences. -/
theorem scheduledPrepared_schemeValid (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    SchemeValid (preparedView (scheduledPrepared a b g n f)) n
      (scheduledCap a b g n) f := by
  obtain ⟨hw,hg',hd,haddr,hend,hterm,hmark,hlocal,hbudget,hdecode⟩ :=
    scheduledScheme_dimensions_locality_and_exactness a b g n f ha hab hg hv
  exact
    { width_pos := hw
      colors_pos := hg'
      dimensions := hd
      addresses := haddr
      incidenceCoverage := scheduledScheme_preserves_signedIncidences a b g n f hv
      endpoints := hend
      termIndices := hterm
      markers := hmark
      twoLocal := hlocal
      degreeBudget := hbudget
      exactDecode := hdecode
      localCheckCongr := scheduledChecks_depend_only_on_cluster a b g n f ha hab hg hv
      adviceNodup := prepared_advice_nodup (scheduledPrepared a b g n f)
      adviceUnique := concrete_full_advice_unique (scheduledPrepared a b g n f)
      splitExistsUnique := exists_unique_compatible_splitAdvice a b g n f hg hv
      splitSound := acceptedAdvice_eq_actualAdvice a b g n f hg hv }

#print axioms scheduledPrepared_schemeValid

end GIR.Geography
