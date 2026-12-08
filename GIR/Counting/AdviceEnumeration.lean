import GIR.Counting.SchemeCounter
import GIR.Scheme.AdviceDomain

open GIR.Scheme

open GIR.Algebra

/-! Exact correspondence of streamed advice enumeration to the finite
Cartesian product in the mathematical scheme contract. -/
namespace GIR.Counting

private theorem foldl_flatMap_exact (f : β → γ → β) (g : α → List γ)
    (xs : List α) (z : β) :
    (xs.flatMap g).foldl f z = xs.foldl (fun a x => (g x).foldl f a) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, ih]

/-- The executable fold visits precisely the specified advice vectors,
in the same order and with the same multiplicity. No commutativity or
additivity of the accumulator is assumed. -/
theorem foldChoices_exact (f : List Int → β → β) (ds : List (List Int))
    (prefixRev : List Int) (z : β) :
    foldChoices f ds prefixRev z =
      (adviceVectors ds).foldl (fun a eta => f (prefixRev.reverse ++ eta) a) z := by
  induction ds generalizing prefixRev z with
  | nil => simp [foldChoices, adviceVectors]
  | cons dom rest ih =>
    rw [foldChoices, adviceVectors, foldl_flatMap_exact]
    induction dom generalizing z with
    | nil => rfl
    | cons v dom hd =>
      simp only [List.foldl_cons]
      rw [ih, List.foldl_map]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact hd _

/-- Starting with an empty prefix is exactly the executable call site. -/
theorem foldChoices_from_empty (f : List Int → β → β) (ds : List (List Int))
    (z : β) :
    foldChoices f ds [] z = (adviceVectors ds).foldl (fun a eta => f eta a) z := by
  simpa using foldChoices_exact f ds [] z

/-- Under the functional scheme contract there is exactly one enumerated
full/partial advice pair accepted by all local checks for a fixed global
assignment and axis. Equality concerns flat vectors, not decoded aliases. -/
theorem accepted_advice_pair_unique (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (x : Nat → Bool) (axis : Nat)
    (ha : axis < s.width) :
    ∃ eta ∈ adviceVectors s.domains, ∃ gamma ∈ adviceVectors s.domains,
      checksAll s (s.unpack eta) (s.unpack gamma) axis x = true ∧
      ∀ e ∈ adviceVectors s.domains, ∀ g ∈ adviceVectors s.domains,
        checksAll s (s.unpack e) (s.unpack g) axis x = true →
        e = eta ∧ g = gamma := by
  obtain ⟨eta, he, had, hu⟩ := h.adviceUnique x
  obtain ⟨gamma, hg, hc, hgu⟩ := h.splitExistsUnique x axis ha eta he had
  refine ⟨eta, he, gamma, hg, hc, ?_⟩
  intro e hem g hgm hcheck
  have hdec := h.splitSound x axis ha e hem g hgm hcheck
  have heq := hu e hem hdec
  subst e
  exact ⟨rfl, hgu g hgm hcheck⟩

#print axioms foldChoices_exact
#print axioms foldChoices_from_empty
#print axioms accepted_advice_pair_unique

end GIR.Counting
