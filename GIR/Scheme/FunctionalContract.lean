import GIR.Scheme.Validity

/-! Semantic views of the functional contract. These are consequences of
SchemeValid, not new assumptions or replacements for its occurrence-level
and encoding-level obligations. -/

namespace GIR.Scheme

/-- A marker has exactly the geographic width and records precisely the
coordinate disagreements between its predicate and referenced variable. -/
def WellFormedGeographicExponent (s : Scheme I H) (i : I) (t : LinearTerm) : Prop :=
  t.degree.length = s.width ∧ ∀ axis < s.width,
    t.degree[axis]! = (if s.predicates[(s.edge i).1]![axis]! ==
      s.variables[t.varId]![axis]! then 0 else 1)

theorem SchemeValid.wellFormedGeographicExponent {s : Scheme I H}
    {n cap : Nat} {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (i : I) (hi : i ∈ s.incidences) (t : LinearTerm) (ht : t ∈ s.terms i) :
    WellFormedGeographicExponent s i t :=
  h.markers i hi t ht

/-- Every coordinate of a valid address belongs to the color domain. -/
theorem SchemeValid.addressCoordinateBound {s : Scheme I H} {n cap : Nat}
    {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (a : List Nat) (hm : a ∈ s.variables ++ s.predicates)
    (axis : Nat) (ha : axis < s.width) : a[axis]! < s.colors := by
  have hh := h.addresses a hm
  have hl : axis < a.length := by simpa [hh.1] using ha
  rw [getElem!_pos a axis hl]
  exact hh.2 _ (List.getElem_mem hl)

/-- A zero marker selects the predicate cluster; a nonzero marker selects
the variable endpoint cluster. These are derived, not new locality axioms. -/
theorem SchemeValid.termCluster {s : Scheme I H} {n cap : Nat}
    {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (i : I) (hi : i ∈ s.incidences) (t : LinearTerm) (ht : t ∈ s.terms i)
    (axis : Nat) (ha : axis < s.width) (remote : Bool)
    (hpart : (t.degree[axis]! != 0) = remote) :
    t.varId < s.variables.length ∧
      s.variables[t.varId]![axis]! =
        (if remote then s.variables[(s.edge i).2]![axis]!
         else s.predicates[(s.edge i).1]![axis]!) := by
  refine ⟨by rw [h.dimensions.1]; exact h.termIndices i hi t ht, ?_⟩
  have hm := (h.wellFormedGeographicExponent i hi t ht).2 axis ha
  cases remote with
  | false =>
    have hz : t.degree[axis]! = 0 := by simpa using hpart
    rw [hz] at hm
    have hb : (s.predicates[(s.edge i).1]![axis]! ==
        s.variables[t.varId]![axis]!) = true := by
      split at hm
      · assumption
      · omega
    simpa using (beq_iff_eq.mp hb).symm
  | true =>
    rcases h.twoLocal i hi t ht axis ha with hlocal | hremote
    · rw [hlocal] at hm
      simp only [BEq.rfl,ite_true] at hm
      rw [hm] at hpart
      contradiction
    · simpa using hremote

/-- Acceptance is a predicate on the actual flat encodings, not on their
decoded values. Membership does not by itself imply single enumeration. -/
def AcceptedEncodedAdvicePair (s : Scheme I H) (axis : Nat)
    (x : Nat → Bool) (eta gamma : List Int) : Prop :=
  eta ∈ adviceVectors s.domains ∧ gamma ∈ adviceVectors s.domains ∧
    checksAll s (s.unpack eta) (s.unpack gamma) axis x = true

/-- Unique accepted encoded pair, retaining genuine advice and the separate
duplicate-free enumeration obligation. -/
def UniqueAcceptedAdvicePair (s : Scheme I H) (axis : Nat) (x : Nat → Bool) : Prop :=
  ∃ eta gamma : List Int, AcceptedEncodedAdvicePair s axis x eta gamma ∧
    s.unpack eta = s.advice x ∧
    ∀ eta' gamma', AcceptedEncodedAdvicePair s axis x eta' gamma' →
      eta' = eta ∧ gamma' = gamma

theorem SchemeValid.uniqueAcceptedAdvicePair {s : Scheme I H}
    {n cap : Nat} {f : GIR.CNF.Formula} (h : SchemeValid s n cap f)
    (axis : Nat) (ha : axis < s.width) (x : Nat → Bool) :
    UniqueAcceptedAdvicePair s axis x := by
  obtain ⟨eta, heta, hvalue, hunique⟩ := h.adviceUnique x
  obtain ⟨gamma, hgamma, hcheck, hsplit⟩ :=
    h.splitExistsUnique x axis ha eta heta hvalue
  refine ⟨eta, gamma, ⟨heta, hgamma, hcheck⟩, hvalue, ?_⟩
  intro eta' gamma' hp
  obtain ⟨heta', hgamma', hcheck'⟩ := hp
  have he : eta' = eta :=
    hunique eta' heta' (h.splitSound x axis ha eta' heta' gamma' hgamma' hcheck')
  subst eta'
  exact ⟨rfl, hsplit gamma' hgamma' hcheck'⟩

#print axioms SchemeValid.addressCoordinateBound
#print axioms SchemeValid.termCluster
#print axioms SchemeValid.wellFormedGeographicExponent
#print axioms SchemeValid.uniqueAcceptedAdvicePair

end GIR.Scheme

