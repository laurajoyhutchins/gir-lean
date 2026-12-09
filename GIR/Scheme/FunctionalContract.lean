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

#print axioms SchemeValid.wellFormedGeographicExponent
#print axioms SchemeValid.uniqueAcceptedAdvicePair

end GIR.Scheme

