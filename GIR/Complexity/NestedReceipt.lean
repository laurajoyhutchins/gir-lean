/- Adapt the source callback-weight and represented accumulator pattern
from original MIT-licensed QueryStreamConstructivePairs.lean
(blob e9b885256c4ed922511e09a10015437f8cd7ee41) and
QueryStreamConstructiveSignatures.lean
(blob 29592fece18b323e18f33e3f5d7b49a4afca6f67),
revision 446b4bdc36340eea298111b1ce37e304cf19ae95.
The induction is over GIR's own binary mask and Cartesian advice folds. -/
import GIR.Complexity.ClusterFactorBudgets
import GIR.Complexity.EnumerationPrefixes
import Mathlib.Tactic

namespace GIR.Complexity
open GIR.Counting GIR.RobustRetrieval

/-- Transport a concrete accumulator projection through the actual list
fold, without constructing a second list of results. -/
theorem foldl_project (xs : List α) (step : β → α → β)
    (step' : γ → α → γ) (project : β → γ) (z : β)
    (h : ∀ a x, project (step a x) = step' (project a) x) :
    project (xs.foldl step z) = xs.foldl step' (project z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,ih,h]

theorem foldChoices_project (ds : List (List α)) (rev : List α)
    (step : List α → β → β) (step' : List α → γ → γ)
    (project : β → γ) (z : β)
    (h : ∀ a x, project (step x a) = step' x (project a)) :
    project (foldChoices step ds rev z) = foldChoices step' ds rev (project z) := by
  induction ds generalizing rev z with
  | nil => exact h z rev.reverse
  | cons dom ds ih =>
    simp only [foldChoices]
    exact foldl_project dom _ _ project z (fun a v => ih (v::rev) a)

theorem foldMasks_project (n cap : Nat) (rev : Mask)
    (step : Mask → β → β) (step' : Mask → γ → γ)
    (project : β → γ) (z : β)
    (h : ∀ a x, project (step x a) = step' x (project a)) :
    project (foldMasks step n cap rev z) = foldMasks step' n cap rev (project z) := by
  induction n generalizing cap rev z with
  | zero => exact h z rev.reverse
  | succ n ih =>
    by_cases hc : cap = 0
    · simp [foldMasks,hc,ih]
    · simp [foldMasks,hc,ih]

/-- The complete streamed counting nest with a metered contraction.
No changes to traversal order, selected masks, or advice decoding. -/
def countSchemeReceiptWith (s : Scheme I H) (cap : Nat)
    (contract : H → H → Nat → Nat → Mask → Int × Nat) : Int × Nat :=
  foldChoices (fun etaFlat total =>
    (List.range s.width).foldl (fun total axis =>
      foldChoices (fun gammaFlat total =>
        foldMasks (fun mask total =>
          let out := contract (s.unpack etaFlat) (s.unpack gammaFlat) axis cap mask
          (total.1+out.1,total.2+out.2))
          s.incidences.length cap [] total) s.domains [] total) total) s.domains [] (0,0)

theorem countSchemeReceiptWith_value (s : Scheme I H) (cap : Nat)
    (contract : H → H → Nat → Nat → Mask → Int × Nat)
    (h : ∀ eta gamma axis cap mask,
      (contract eta gamma axis cap mask).1 = schemeContract s eta gamma axis cap mask) :
    (countSchemeReceiptWith s cap contract).1 = countScheme s cap := by
  unfold countSchemeReceiptWith countScheme
  apply foldChoices_project
  intro a eta
  apply foldl_project
  intro z axis
  apply foldChoices_project
  intro v gamma
  apply foldMasks_project
  intro w mask
  simp [h]

/-- Actual polynomial contraction receipt at every leaf. This accounts
only for the charges supplied by that receipt, not for unmetered
factor construction, checks, or outer recursion and arithmetic. -/
def countPolynomialReceipt (s : Scheme I H) (cap : Nat) : Int × Nat :=
  countSchemeReceiptWith s cap (contractionPolynomialReceipt s)

theorem countPolynomialReceipt_value (s : Scheme I H) (cap : Nat) :
    (countPolynomialReceipt s cap).1 = countScheme s cap :=
  countSchemeReceiptWith_value s cap _ (contractionPolynomialReceipt_value s)

private theorem foldl_charge_growth (xs : List α) (step : β → α → β)
    (cost : β → Nat) (z : β) (C : Nat)
    (h : ∀ x ∈ xs, ∀ a, cost (step a x) ≤ cost a+C) :
    cost (xs.foldl step z) ≤ cost z+xs.length*C := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have hz := h x (by simp) z
    have ht := ih (step z x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem foldChoices_charge_growth (ds : List (List Int))
    (step : List Int → β → β) (cost : β → Nat) (z : β) (C : Nat)
    (h : ∀ x ∈ adviceVectors ds, ∀ a, cost (step x a) ≤ cost a+C) :
    cost (foldChoices step ds [] z) ≤ cost z+domainCard ds*C := by
  rw [foldChoices_from_empty,← adviceVectors_card]
  exact foldl_charge_growth _ _ _ _ _ h

theorem foldMasks_charge_growth (n cap : Nat) (rev : Mask)
    (step : Mask → β → β) (cost : β → Nat) (z : β) (C : Nat)
    (h : ∀ x a, cost (step x a) ≤ cost a+C) :
    cost (foldMasks step n cap rev z) ≤ cost z+maskLeafCount n cap*C := by
  induction n generalizing cap rev z with
  | zero => simpa [foldMasks,maskLeafCount] using h rev.reverse z
  | succ n ih =>
    have hf := ih cap (false::rev) z
    by_cases hc : cap = 0
    · simpa [foldMasks,maskLeafCount,hc] using hf
    · have ht := ih (cap-1) (true::rev) (foldMasks step n cap (false::rev) z)
      simp only [foldMasks,maskLeafCount,hc,ite_false,Nat.add_mul]
      omega

/-- Weighted callback accounting on the actual full counting nest.
The per-contraction premise is restricted to actual enumerated advice
and axes. No uniform bound on arbitrary advice is required. -/
theorem countSchemeReceiptWith_cost (s : Scheme I H) (cap C : Nat)
    (contract : H → H → Nat → Nat → Mask → Int × Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        (contract (s.unpack eta) (s.unpack gamma) axis cap mask).2 ≤ C) :
    (countSchemeReceiptWith s cap contract).2 ≤
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap * s.width*C := by
  let D := domainCard s.domains
  let V := maskLeafCount s.incidences.length cap
  let inner := fun (eta gamma : List Int) (axis : Nat) (z : Int × Nat) =>
    foldMasks (fun mask a =>
      let out := contract (s.unpack eta) (s.unpack gamma) axis cap mask
      (a.1+out.1,a.2+out.2)) s.incidences.length cap [] z
  have hi (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (gamma : List Int) (hg : gamma ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : Int × Nat) :
      (inner eta gamma axis z).2 ≤ z.2+V*C := by
    apply foldMasks_charge_growth
    intro mask a
    exact Nat.add_le_add_left (h eta he gamma hg axis ha mask) _
  let middle := fun (eta : List Int) (axis : Nat) (z : Int × Nat) =>
    foldChoices (fun gamma a => inner eta gamma axis a) s.domains [] z
  have hm (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : Int × Nat) :
      (middle eta axis z).2 ≤ z.2+D*(V*C) := by
    apply foldChoices_charge_growth
    intro gamma hg a
    exact hi eta he gamma hg axis ha a
  let outer := fun (eta : List Int) (z : Int × Nat) =>
    (List.range s.width).foldl (fun a axis => middle eta axis a) z
  have ho (eta : List Int) (he : eta ∈ adviceVectors s.domains) (z : Int × Nat) :
      (outer eta z).2 ≤ z.2+s.width*(D*(V*C)) := by
    exact foldl_charge_growth (List.range s.width)
      (fun a axis => middle eta axis a) Prod.snd z (D*(V*C))
      (fun axis ha a => hm eta he axis (List.mem_range.mp ha) a)
  have hh := foldChoices_charge_growth s.domains outer Prod.snd ((0 : Int),0)
    (s.width*(D*(V*C))) ho
  change (countSchemeReceiptWith s cap contract).2 ≤ _ at hh
  calc
    _ ≤ 0+D*(s.width*(D*(V*C))) := hh
    _ = _ := by change 0+D*(s.width*(D*(V*C))) = D^2*V*s.width*C; ring

#print axioms foldl_project
#print axioms foldChoices_project
#print axioms foldMasks_project
#print axioms countSchemeReceiptWith_value
#print axioms countPolynomialReceipt_value
#print axioms foldChoices_charge_growth
#print axioms foldMasks_charge_growth
#print axioms countSchemeReceiptWith_cost
end GIR.Complexity
