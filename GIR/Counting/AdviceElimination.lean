import GIR.Counting.GlobalContraction

/-! Eliminate the two advice enumerations over flat vectors.
No equality or injectivity on the decoded advice type H is assumed. -/
namespace GIR.Counting
open GIR.RobustRetrieval ClusterEnumeration

private theorem int_sum_map_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem int_sum_map_zero (xs : List α) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Finite Fubini for signed coefficient sums. -/
theorem int_sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; exact (int_sum_map_zero ys).symm
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [int_sum_map_add]

theorem sum_indicator_eq_of_nodup [DecidableEq α] (xs : List α) (x : α) (v : Int)
    (hn : xs.Nodup) (hx : x ∈ xs) :
    (xs.map fun y => if y = x then v else 0).sum = v := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have h := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      have hz : (ys.map fun y => if y = x then v else 0) = ys.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro z hz
        have he : z ≠ x := fun h' => h.1 (h' ▸ hz)
        simp [he]
      simp [hz,int_sum_map_zero]
    · have hne : y ≠ x := fun he => h.1 (he.symm ▸ ht)
      simp [hne,ih h.2 ht]

/-- Exactly one flat pair passes the checks, even if unpack is not
globally injective. The genuine eta has the uniqueness supplied by the
contract, and gamma is unique among the enumerated passing vectors. -/
theorem exists_acceptedAdvicePair_iff_eq (s : Scheme I H) (n cap : Nat) (f : Formula)
    (h : SchemeValid s n cap f) (axis : Nat) (ha : axis < s.width)
    (x : Nat → Bool) :
    ∃ eta₀ ∈ adviceVectors s.domains, ∃ gamma₀ ∈ adviceVectors s.domains,
      s.unpack eta₀ = s.advice x ∧
      ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
        checksAll s (s.unpack eta) (s.unpack gamma) axis x = true ↔
          eta = eta₀ ∧ gamma = gamma₀ := by
  obtain ⟨e,he,heq,heu⟩ := h.adviceUnique x
  obtain ⟨g,hg,hcheck,hgu⟩ := h.splitExistsUnique x axis ha e he heq
  refine ⟨e,he,g,hg,heq,?_⟩
  intro eta heta gamma hgamma
  constructor
  · intro hc
    have he' := heu eta heta (h.splitSound x axis ha eta heta gamma hgamma hc)
    subst eta
    exact ⟨rfl,hgu gamma hgamma hc⟩
  · rintro ⟨rfl,rfl⟩
    exact hcheck

theorem ownedSum_sum_advice_eq_genuineWord (s : Scheme I H) (n cap : Nat) (f : Formula)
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
      exact sum_indicator_eq_of_nodup _ _ _ h.adviceNodup hg
    · simp [hh,int_sum_map_zero]
  rw [he']
  exact sum_indicator_eq_of_nodup _ _ _ h.adviceNodup he

/-- Reindex the actual fixed-axis, fixed-selection contraction sum
over both flat advice domains. The owner filter is preserved. -/
theorem schemeContract_sum_advice_eq_genuineAssignmentSum (s : Scheme I H) (n cap : Nat) (f : Formula)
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
  have hswap : (ds.map fun eta => (ds.map fun gamma => (ws.map (v eta gamma)).sum).sum) =
      ds.map (fun eta => (ws.map fun w => (ds.map fun gamma => v eta gamma w).sum).sum) := by
    apply List.map_congr_left
    intro eta _
    exact int_sum_swap ds ws (v eta)
  rw [hswap,int_sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact ownedSum_sum_advice_eq_genuineWord s n cap f h axis ha selection (wordAssignment s w)

#print axioms exists_acceptedAdvicePair_iff_eq
#print axioms int_sum_swap
#print axioms sum_indicator_eq_of_nodup
#print axioms ownedSum_sum_advice_eq_genuineWord
#print axioms schemeContract_sum_advice_eq_genuineAssignmentSum

/-- Compatibility names for concurrently developed milestone branches. -/
abbrev genuineAdvicePair := @exists_acceptedAdvicePair_iff_eq
abbrev schemeContract_advice_sum := @schemeContract_sum_advice_eq_genuineAssignmentSum
abbrev advice_sums_at_word := @ownedSum_sum_advice_eq_genuineWord
abbrev int_sum_single := @sum_indicator_eq_of_nodup


end GIR.Counting
