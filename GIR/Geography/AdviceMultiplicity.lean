import GIR.Geography.AdviceEnumeration

open GIR.Scheme

/-! Multiplicity of the actual Cartesian advice domain. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

/-- Distinct coordinate options produce distinct complete flat vectors,
including the empty product. -/
theorem adviceVectors_nodup_of_domains (ds : List (List Int))
    (h : ∀ d ∈ ds, d.Nodup) : (adviceVectors ds).Nodup := by
  induction ds with
  | nil => simp [adviceVectors]
  | cons d ds ih =>
    have htail := ih (fun e he => h e (by simp [he]))
    have hd := h d (by simp)
    have aux (dom : List Int) (hn : dom.Nodup) :
        (dom.flatMap fun v => (adviceVectors ds).map (v :: ·)).Nodup := by
      induction dom with
      | nil => simp
      | cons v vs iv =>
        have hv := List.nodup_cons.mp hn
        simp only [List.flatMap_cons,List.nodup_append]
        refine ⟨?_,iv hv.2,?_⟩
        · exact List.Pairwise.map (v :: ·) (fun a b hab he => hab (List.cons.inj he).2) htail
        · intro a ha b hb he
          obtain ⟨tail,_,rfl⟩ := List.mem_map.mp ha
          obtain ⟨w,hw,hb'⟩ := List.mem_flatMap.mp hb
          obtain ⟨tail',_,rfl⟩ := List.mem_map.mp hb'
          exact hv.1 ((List.cons.inj he).1.symm ▸ hw)
    exact aux d hd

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

end GIR.Counting
