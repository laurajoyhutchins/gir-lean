import GIR.Counting.AdviceEnumeration
import GIR.Complexity.Enumeration.TraversalProjection

/-! Admission invariant of the actual reverse-cons batch traversal.
The mask length and advice/axis membership come from the enumerators,
not from assumptions on arbitrary generated records. -/
namespace GIR.Complexity.BatchTraversal
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

private theorem foldl_all (xs : List α) (step : β → α → β) (P : β → Prop)
    (z : β) (hz : P z) (hs : ∀ x ∈ xs, ∀ a, P a → P (step a x)) :
    P (xs.foldl step z) := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    exact ih _ (hs x (by simp) z hz) (fun y hy => hs y (List.mem_cons_of_mem _ hy))

private theorem choices_all (ds : List (List Int)) (step : List Int → β → β)
    (P : β → Prop) (z : β) (hz : P z)
    (hs : ∀ x ∈ adviceVectors ds, ∀ a, P a → P (step x a)) :
    P (foldChoices step ds [] z) := by
  rw [foldChoices_from_empty]
  exact foldl_all _ _ _ _ hz hs

private theorem masks_all (n cap : Nat) (rev : Mask) (step : Mask → β → β)
    (P : β → Prop) (z : β) (hz : P z)
    (hs : ∀ x, x.length = n+rev.length → ∀ a, P a → P (step x a)) :
    P (foldMasks step n cap rev z) := by
  induction n generalizing cap rev z with
  | zero => exact hs rev.reverse (by simp) z hz
  | succ n ih =>
    have hf := ih cap (false::rev) z hz (fun x hx a ha => hs x (by simp at hx; omega) a ha)
    by_cases hc : cap = 0
    · simpa [foldMasks,hc] using hf
    · have ht := ih (cap-1) (true::rev) _ hf (fun x hx a ha => hs x (by simp at hx; omega) a ha)
      simpa [foldMasks,hc] using ht

/-- Every actually emitted record satisfies P, provided its producer does
on the enumerated advice, valid axes and full-length masks. -/
theorem traversal_all (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β)
    (P : β → Prop)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask, mask.length = s.incidences.length →
        P (emit (s.unpack eta) (s.unpack gamma) axis mask)) :
    ∀ b ∈ (foldChoices (fun etaFlat acc =>
      (List.range s.width).foldl (fun acc axis =>
        foldChoices (fun gammaFlat acc =>
          foldMasks (fun mask acc => emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask :: acc)
            s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []).reverse,
      P b := by
  let inv := fun (xs : List β) => ∀ b ∈ xs, P b
  have he : inv ([] : List β) := by simp [inv]
  have hrev : inv (foldChoices (fun etaFlat acc =>
      (List.range s.width).foldl (fun acc axis =>
        foldChoices (fun gammaFlat acc =>
          foldMasks (fun mask acc => emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask :: acc)
            s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []) := by
    apply choices_all _ _ inv _ he
    intro eta heta a ha
    apply foldl_all _ _ inv _ ha
    intro axis haxis b hb
    apply choices_all _ _ inv _ hb
    intro gamma hgamma c hc
    apply masks_all _ _ _ _ inv _ hc
    intro mask hm d hd x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h eta heta gamma hgamma axis (List.mem_range.mp haxis) mask (by simpa using hm)
    · exact hd x hx
  intro b hb
  exact hrev b (List.mem_reverse.mp hb)

#print axioms traversal_all
end GIR.Complexity.BatchTraversal

/-! The common mathematical collector, independent of encoded records. -/
namespace GIR.Complexity.BatchMassEnvelope
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def collectRev (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β) : List β :=
  foldChoices (fun etaFlat acc =>
    (List.range s.width).foldl (fun acc axis =>
      foldChoices (fun gammaFlat acc =>
        foldMasks (fun mask acc => emit (s.unpack etaFlat) (s.unpack gammaFlat) axis mask :: acc)
          s.incidences.length cap [] acc) s.domains [] acc) acc) s.domains [] []

def collect (s : Scheme I H) (cap : Nat) (emit : H → H → Nat → Mask → β) : List β :=
  (collectRev s cap emit).reverse

/-- A collector's value is independent of its output representation. -/
theorem collectedRev_values (s : Scheme I H) (cap : Nat)
    (emit : H → H → Nat → Mask → β) (value : β → Int)
    (h : ∀ eta gamma axis mask,
      value (emit eta gamma axis mask) = schemeContract s eta gamma axis cap mask) :
    ((collectRev s cap emit).map value).sum =
      countWithScheme s cap := by
  simp only [collectRev, countWithScheme, countWithContraction, countWithTraversal]
  apply TraversalProjection.choices_project (m := fun bs : List β => (bs.map value).sum)
  intro etaFlat acc
  apply TraversalProjection.foldl_project (m := fun bs : List β => (bs.map value).sum)
  intro a axis
  apply TraversalProjection.choices_project (m := fun bs : List β => (bs.map value).sum)
  intro gammaFlat z
  apply TraversalProjection.masks_project (m := fun bs : List β => (bs.map value).sum)
  intro mask bs
  simp only [List.map_cons,List.sum_cons,h]
  omega

#print axioms collectedRev_values
end GIR.Complexity.BatchMassEnvelope
