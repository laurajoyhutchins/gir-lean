import GIR.Complexity.Representation.SignedTotals
import GIR.Counting.AdviceEnumeration
import GIR.Algebra.PolynomialMass

/-! Adapt the projection/callback-weight pattern of NestedReceipt (#97)
to the actual two-bucket accumulator. Charge every physical coefficient,
not merely the absolute signed result of each contraction. Core-only.
The contraction mass hypothesis is restricted to enumerated advice. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

/-- The very same physical product computed by schemeContract. -/
def contractPoly (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) : Poly :=
  product s.width ((List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color (s.incidences.zip mask))

def totalMass (a : SignedTotals) : Nat := a.positive+a.negative

/-- One contraction adds precisely its owned coefficients to the two buckets. -/
def contractTotals (s : Scheme I H) (cap axis : Nat) (eta gamma : H)
    (mask : Mask) (a : SignedTotals) : SignedTotals :=
  ownedTotals cap axis (contractPoly s eta gamma axis mask) a

theorem contractTotals_value (s : Scheme I H) (cap axis : Nat) (eta gamma : H)
    (mask : Mask) (a : SignedTotals) :
    (contractTotals s cap axis eta gamma mask a).value =
      a.value + schemeContract s eta gamma axis cap mask := by
  exact ownedTotals_value _ _ _ _

theorem contractTotals_mass (s : Scheme I H) (cap axis : Nat) (eta gamma : H)
    (mask : Mask) (a : SignedTotals) :
    totalMass (contractTotals s cap axis eta gamma mask a) ≤
      totalMass a + coefficientMass (contractPoly s eta gamma axis mask) := by
  simpa only [coefficientMass_eq_sum_natAbs, totalMass, contractTotals] using
    (ownedTotals_mass cap axis (contractPoly s eta gamma axis mask) a)

private theorem foldl_project (xs : List α) (f : β → α → β) (g : γ → α → γ)
    (project : β → γ) (z : β) (h : ∀ a x, project (f a x) = g (project a) x) :
    project (xs.foldl f z) = xs.foldl g (project z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, h]

private theorem choices_project (ds : List (List α)) (rev : List α)
    (f : List α → β → β) (g : List α → γ → γ) (project : β → γ) (z : β)
    (h : ∀ a x, project (f x a) = g x (project a)) :
    project (foldChoices f ds rev z) = foldChoices g ds rev (project z) := by
  induction ds generalizing rev z with
  | nil => exact h z rev.reverse
  | cons dom ds ih =>
    simp only [foldChoices]
    exact foldl_project dom _ _ project z (fun a v => ih (v::rev) a)

private theorem masks_project (n cap : Nat) (rev : Mask)
    (f : Mask → β → β) (g : Mask → γ → γ) (project : β → γ) (z : β)
    (h : ∀ a x, project (f x a) = g x (project a)) :
    project (foldMasks f n cap rev z) = foldMasks g n cap rev (project z) := by
  induction n generalizing cap rev z with
  | zero => exact h z rev.reverse
  | succ n ih =>
    by_cases hc : cap = 0 <;> simp [foldMasks,hc,ih]

/-- Actual counting nest with the same traversal order and ownership test. -/
def countSchemeTotalsFrom (s : Scheme I H) (cap : Nat) (a : SignedTotals) : SignedTotals :=
  foldChoices (fun etaFlat total =>
    (List.range s.width).foldl (fun total axis =>
      foldChoices (fun gammaFlat total =>
        foldMasks (fun mask total =>
          contractTotals s cap axis (s.unpack etaFlat) (s.unpack gammaFlat) mask total)
          s.incidences.length cap [] total) s.domains [] total) total) s.domains [] a

def countSchemeTotals (s : Scheme I H) (cap : Nat) : SignedTotals :=
  countSchemeTotalsFrom s cap ⟨0,0⟩

/-- End-to-end signed value correspondence at the executable fold level.
This is not yet geographic correctness or machine refinement. -/
theorem countSchemeTotals_value (s : Scheme I H) (cap : Nat) :
    (countSchemeTotals s cap).value = countWithScheme s cap := by
  unfold countSchemeTotals countSchemeTotalsFrom countWithScheme
  change SignedTotals.value (foldChoices _ _ [] ⟨0,0⟩) = _
  apply choices_project
  intro a eta
  apply foldl_project
  intro z axis
  apply choices_project
  intro v gamma
  apply masks_project
  intro w mask
  exact contractTotals_value _ _ _ _ _ _ _

private theorem foldl_growth (xs : List α) (step : β → α → β)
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

private theorem choices_growth (ds : List (List Int))
    (step : List Int → β → β) (cost : β → Nat) (z : β) (C : Nat)
    (h : ∀ x ∈ adviceVectors ds, ∀ a, cost (step x a) ≤ cost a+C) :
    cost (foldChoices step ds [] z) ≤ cost z+(adviceVectors ds).length*C := by
  rw [foldChoices_from_empty]
  exact foldl_growth _ _ _ _ _ h

/-- Number of visits to the actual bounded-mask callback, not an alternate
mask enumeration. The existing maskLeafCount theorem identifies this. -/
def maskVisits (n cap : Nat) : Nat := foldMasks (fun _ a => a+1) n cap [] 0

private theorem mask_count (n cap : Nat) (rev : Mask) (z : Nat) :
    foldMasks (fun _ a => a+1) n cap rev z = z+maskVisits n cap := by
  induction n generalizing cap rev z with
  | zero => rfl
  | succ n ih =>
    unfold maskVisits
    by_cases hc : cap = 0 <;> simp [foldMasks,hc,ih,Nat.add_assoc]

private theorem masks_growth (n cap : Nat) (rev : Mask)
    (step : Mask → β → β) (cost : β → Nat) (z : β) (C : Nat)
    (h : ∀ x a, cost (step x a) ≤ cost a+C) :
    cost (foldMasks step n cap rev z) ≤ cost z+maskVisits n cap*C := by
  induction n generalizing cap rev z with
  | zero => simpa [foldMasks,maskVisits] using h rev.reverse z
  | succ n ih =>
    have hf := ih cap (false::rev) z
    have hv : maskVisits (n+1) cap = maskVisits n cap +
        (if cap = 0 then 0 else maskVisits n (cap-1)) := by
      change foldMasks (fun _ a => a+1) (n+1) cap [] 0 = _
      by_cases hc : cap = 0 <;>
        simp only [foldMasks, beq_iff_eq, hc, ite_true, ite_false, mask_count n, Nat.zero_add, Nat.add_zero]
    by_cases hc : cap = 0
    · rw [hv]
      simpa [foldMasks,hc] using hf
    · have ht := ih (cap-1) (true::rev) (foldMasks step n cap (false::rev) z)
      simp only [foldMasks,hv,hc,ite_false,Nat.add_mul,beq_iff_eq] 
      omega

/-- Shared cost envelope for the actual advice/axis/mask traversal.
The callback changes an arbitrary accumulator; the charge is any natural
projection that increases by at most C at each enumerated callback. -/
theorem nestedCallback_growth (s : Scheme I H) (cap C : Nat) (a : β)
    (step : H → H → Nat → Mask → β → β) (cost : β → Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask z,
        cost (step (s.unpack eta) (s.unpack gamma) axis mask z) ≤ cost z+C) :
    cost (foldChoices (fun etaFlat total =>
      (List.range s.width).foldl (fun total axis =>
        foldChoices (fun gammaFlat total =>
          foldMasks (fun mask total => step (s.unpack etaFlat) (s.unpack gammaFlat) axis mask total)
            s.incidences.length cap [] total) s.domains [] total) total) s.domains [] a) ≤
      cost a + (adviceVectors s.domains).length *
        (s.width*((adviceVectors s.domains).length*(maskVisits s.incidences.length cap*C))) := by
  let D := (adviceVectors s.domains).length
  let V := maskVisits s.incidences.length cap
  let inner := fun (eta gamma : List Int) (axis : Nat) (z : β) =>
    foldMasks (fun mask total => step (s.unpack eta) (s.unpack gamma) axis mask total)
      s.incidences.length cap [] z
  have hi (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (gamma : List Int) (hg : gamma ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : β) :
      cost (inner eta gamma axis z) ≤ cost z+V*C := by
    apply masks_growth
    intro mask b
    exact h eta he gamma hg axis ha mask b
  let middle := fun (eta : List Int) (axis : Nat) (z : β) =>
    foldChoices (fun gamma a => inner eta gamma axis a) s.domains [] z
  have hm (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : β) :
      cost (middle eta axis z) ≤ cost z+D*(V*C) := by
    apply choices_growth
    intro gamma hg b
    exact hi eta he gamma hg axis ha b
  let outer := fun (eta : List Int) (z : β) =>
    (List.range s.width).foldl (fun b axis => middle eta axis b) z
  have ho (eta : List Int) (he : eta ∈ adviceVectors s.domains) (z : β) :
      cost (outer eta z) ≤ cost z+s.width*(D*(V*C)) := by
    have hh := foldl_growth (List.range s.width)
      (fun b axis => middle eta axis b) cost z (D*(V*C))
      (fun axis ha b => hm eta he axis (List.mem_range.mp ha) b)
    simpa [outer] using hh
  exact choices_growth s.domains outer cost a (s.width*(D*(V*C))) ho

/-- Uniform bound on BOTH buckets, with arbitrary starting totals. Each
callback is bounded by the mass of the actual product, even if all of its
signed owned coefficients cancel. No bound on nonenumerated advice. -/
theorem countSchemeTotalsFrom_mass (s : Scheme I H) (cap C : Nat) (a : SignedTotals)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        coefficientMass (contractPoly s (s.unpack eta) (s.unpack gamma) axis mask) ≤ C) :
    totalMass (countSchemeTotalsFrom s cap a) ≤ totalMass a +
      (adviceVectors s.domains).length *
        (s.width*((adviceVectors s.domains).length*(maskVisits s.incidences.length cap*C))) := by
  exact nestedCallback_growth s cap C a
    (fun eta gamma axis mask z => contractTotals s cap axis eta gamma mask z) totalMass
    (fun eta he gamma hg axis ha mask z => Nat.le_trans (contractTotals_mass _ _ _ _ _ _ _)
      (Nat.add_le_add_left (h eta he gamma hg axis ha mask) _))

#print axioms contractTotals_value
#print axioms contractTotals_mass
#print axioms countSchemeTotals_value
#print axioms nestedCallback_growth
#print axioms countSchemeTotalsFrom_mass
end GIR.Complexity
