import GIR.Counting.GlobalContraction
import GIR.Foundations.FiniteSums
import GIR.Scheme.FunctionalContract

open GIR.Scheme

open GIR.Algebra

/-! Eliminate the two advice enumerations over flat vectors.
No equality or injectivity on the decoded advice type H is assumed. -/
namespace GIR.Counting
open GIR.RobustRetrieval ClusterEnumeration

/-- Exactly one flat pair passes the checks, even if unpack is not
globally injective. The genuine eta has the uniqueness supplied by the
contract, and gamma is unique among the enumerated passing vectors. -/
theorem exists_acceptedAdvicePair_iff_eq (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width)
    (x : Nat → Bool) :
    ∃ eta₀ ∈ adviceVectors s.domains, ∃ gamma₀ ∈ adviceVectors s.domains,
      s.unpack eta₀ = s.advice x ∧
      ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
        checksAll s (s.unpack eta) (s.unpack gamma) axis x = true ↔
          eta = eta₀ ∧ gamma = gamma₀ := by
  obtain ⟨e,g,⟨he,hg,hcheck⟩,heq,hunique⟩ := h.uniqueAcceptedAdvicePair axis ha x
  refine ⟨e,he,g,hg,heq,?_⟩
  intro eta heta gamma hgamma
  constructor
  · intro hc
    exact hunique eta gamma ⟨heta,hgamma,hc⟩
  · rintro ⟨rfl,rfl⟩
    exact hcheck

theorem ownedSum_sum_advice_eq_genuineWord (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width)
    (selection : Mask) (x : Nat → Bool) :
    ((adviceVectors s.domains).map fun eta =>
      ((adviceVectors s.domains).map fun gamma =>
        ownedSum cap axis (globalChecked s (s.unpack eta) (s.unpack gamma) axis selection x)).sum).sum =
      ownedSum cap axis (globalUnchecked s (s.advice x) axis selection x) := by
  obtain ⟨e,he,g,hg,heq,hiff⟩ := exists_acceptedAdvicePair_iff_eq s n cap f h axis ha x
  let v := ownedSum cap axis (globalUnchecked s (s.advice x) axis selection x)
  have he' : ((adviceVectors s.domains).map fun eta =>
      ((adviceVectors s.domains).map fun gamma =>
        ownedSum cap axis (globalChecked s (s.unpack eta) (s.unpack gamma) axis selection x)).sum) =
      (adviceVectors s.domains).map (fun eta => if eta = e then v else 0) := by
    apply List.map_congr_left
    intro eta heta
    have hg' : ((adviceVectors s.domains).map fun gamma =>
        ownedSum cap axis (globalChecked s (s.unpack eta) (s.unpack gamma) axis selection x)) =
        (adviceVectors s.domains).map (fun gamma =>
          if eta = e ∧ gamma = g then v else 0) := by
      apply List.map_congr_left
      intro gamma hgamma
      rw [globalChecked_eq_ite_checksAll]
      change ownedSum cap axis (if checksAll s (s.unpack eta) (s.unpack gamma) axis x
        then globalUnchecked s (s.unpack eta) axis selection x else []) =
        if eta = e ∧ gamma = g then v else 0
      by_cases hh : eta = e ∧ gamma = g
      · have hc := (hiff eta heta gamma hgamma).mpr hh
        obtain ⟨rfl,rfl⟩ := hh
        rw [hc]
        simp only [ite_true,heq,and_self]
        rfl
      · have hc : checksAll s (s.unpack eta) (s.unpack gamma) axis x ≠ true :=
          fun hcheck => hh ((hiff eta heta gamma hgamma).mp hcheck)
        simp only [hc,hh,ite_false] <;> rfl
    rw [hg']
    by_cases hh : eta = e
    · simp only [hh,true_and,ite_true]
      simpa only [beq_iff_eq, eq_comm (a := g)] using GIR.FiniteSums.sum_single _ g v h.adviceNodup hg
    · simp [hh,GIR.FiniteSums.sum_map_zero]
  rw [he']
  simpa only [beq_iff_eq, eq_comm (a := e)] using GIR.FiniteSums.sum_single _ e v h.adviceNodup he

/-- Reindex the actual fixed-axis, fixed-selection contraction sum
over both flat advice domains. The owner filter is preserved. -/
theorem schemeContract_sum_advice_eq_genuineAssignmentSum (s : Scheme I H) (n cap : Nat) (f : GIR.CNF.Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width)
    (selection : Mask) :
    ((adviceVectors s.domains).map fun eta =>
      ((adviceVectors s.domains).map fun gamma =>
        schemeContract s (s.unpack eta) (s.unpack gamma) axis cap selection).sum).sum =
      ((words s.variables.length).map fun w =>
        ownedSum cap axis (globalUnchecked s (s.advice (wordAssignment s w))
          axis selection (wordAssignment s w))).sum := by
  let ws := words s.variables.length
  let ds := adviceVectors s.domains
  let v := fun eta gamma w =>
    ownedSum cap axis (globalChecked s (s.unpack eta) (s.unpack gamma) axis selection (wordAssignment s w))
  have he : (ds.map fun eta => (ds.map fun gamma =>
      schemeContract s (s.unpack eta) (s.unpack gamma) axis cap selection).sum) =
      ds.map (fun eta => (ds.map fun gamma => (ws.map (v eta gamma)).sum).sum) := by
    apply List.map_congr_left
    intro eta _
    congr 1
    apply List.map_congr_left
    intro gamma _
    exact schemeContract_eq_globalAssignmentSum s n cap f h (s.unpack eta) (s.unpack gamma) axis ha selection
  change (ds.map fun eta => (ds.map fun gamma =>
      schemeContract s (s.unpack eta) (s.unpack gamma) axis cap selection).sum).sum = _
  rw [he]
  rw [GIR.FiniteSums.sum_swap_three ds ds ws v]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact ownedSum_sum_advice_eq_genuineWord s n cap f h axis ha selection (wordAssignment s w)

#print axioms exists_acceptedAdvicePair_iff_eq
#print axioms ownedSum_sum_advice_eq_genuineWord
#print axioms schemeContract_sum_advice_eq_genuineAssignmentSum


end GIR.Counting
