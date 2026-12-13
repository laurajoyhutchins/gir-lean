import GIR.Geography.AdviceEnumeration

open GIR.Scheme

/-! Multiplicity of the actual Cartesian advice domain. -/
namespace GIR.Geography
open GIR.RobustRetrieval

/-- Distinct coordinate options produce distinct complete flat vectors,
including the empty product. -/
theorem adviceVectors_nodup_of_domains (ds : List (List Int))
    (h : ∀ d ∈ ds, d.Nodup) : (adviceVectors ds).Nodup :=
  GIR.cartesianWords_nodup ds h

theorem hintDomains_nodup (p : Prepared) :
    ∀ d ∈ hintDomains p, d.Nodup := by
  intro d hd
  unfold hintDomains at hd
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hd
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp hb
  exact List.Pairwise.map Int.ofNat (fun a b hab he => hab (by simpa using congrArg Int.toNat he)) List.nodup_range

theorem prepared_advice_nodup (p : Prepared) :
    (adviceVectors (preparedView p).domains).Nodup :=
  adviceVectors_nodup_of_domains (hintDomains p) (hintDomains_nodup p)

#print axioms adviceVectors_nodup_of_domains
#print axioms hintDomains_nodup
#print axioms prepared_advice_nodup

end GIR.Geography
