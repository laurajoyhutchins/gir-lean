import GIR.Complexity.NestedVisits
import GIR.Complexity.AdviceBudget
import GIR.Complexity.RetrievalMagnitude
import Mathlib.Tactic

/-! Magnitude of the actual nested signed accumulator. All premises about
contractions concern only enumerated flat advice; no bound on arbitrary
malformed hints is needed. The generic growth lemmas allow arbitrary
starting accumulators and thus also apply to partial folds. -/
namespace GIR.Complexity
open GIR.Counting GIR.RobustRetrieval GIR.Embedding

theorem foldl_natAbs_growth (xs : List α) (step : Int → α → Int)
    (z : Int) (C : Nat)
    (h : ∀ x ∈ xs, ∀ a, (step a x).natAbs ≤ a.natAbs+C) :
    (xs.foldl step z).natAbs ≤ z.natAbs+xs.length*C := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (step z x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hz := h x (by simp) z
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem adviceVectors_card (ds : List (List Int)) :
    (adviceVectors ds).length = domainCard ds := by
  have h := foldChoices_count ds [] 0
  rw [foldChoices_from_empty] at h
  have hf (xs : List (List Int)) (z : Nat) :
      xs.foldl (fun a _ => a+1) z = z+xs.length := by
    induction xs generalizing z with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [hf] at h
  simpa [domainCard] using h

theorem foldChoices_natAbs_growth (ds : List (List Int))
    (step : List Int → Int → Int) (z : Int) (C : Nat)
    (h : ∀ eta ∈ adviceVectors ds, ∀ a, (step eta a).natAbs ≤ a.natAbs+C) :
    (foldChoices step ds [] z).natAbs ≤ z.natAbs+domainCard ds*C := by
  rw [foldChoices_from_empty,← adviceVectors_card]
  exact foldl_natAbs_growth _ _ _ _ h

theorem foldMasks_natAbs_growth (n cap : Nat) (prefixRev : Mask)
    (step : Mask → Int → Int) (z : Int) (C : Nat)
    (h : ∀ mask a, (step mask a).natAbs ≤ a.natAbs+C) :
    (foldMasks step n cap prefixRev z).natAbs ≤ z.natAbs+maskLeafCount n cap*C := by
  induction n generalizing cap prefixRev z with
  | zero => simpa [foldMasks,maskLeafCount] using h prefixRev.reverse z
  | succ n ih =>
    have hfalse := ih cap (false::prefixRev) z
    by_cases hc : cap = 0
    · simpa [foldMasks,maskLeafCount,hc] using hfalse
    · have htrue := ih (cap-1) (true::prefixRev)
        (foldMasks step n cap (false::prefixRev) z)
      simp only [foldMasks,maskLeafCount,hc,if_false,Nat.add_mul]
      omega

/-- Actual outer signed sum. Restriction to enumerated advice is essential:
the concrete decoder bound holds on that domain, not on arbitrary hints. -/
theorem countScheme_natAbs_le (s : Scheme I H) (cap C : Nat)
    (h : ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
      ∀ axis < s.width, ∀ mask,
        (schemeContract s (s.unpack eta) (s.unpack gamma) axis cap mask).natAbs ≤ C) :
    (countScheme s cap).natAbs ≤
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap * s.width*C := by
  let D := domainCard s.domains
  let V := maskLeafCount s.incidences.length cap
  let inner := fun (eta gamma : List Int) (axis : Nat) (z : Int) =>
    foldMasks (fun mask a => a+schemeContract s (s.unpack eta) (s.unpack gamma) axis cap mask)
      s.incidences.length cap [] z
  have hi (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (gamma : List Int) (hg : gamma ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : Int) :
      (inner eta gamma axis z).natAbs ≤ z.natAbs+V*C := by
    apply foldMasks_natAbs_growth
    intro mask a
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (h eta he gamma hg axis ha mask) _)
  let middle := fun (eta : List Int) (axis : Nat) (z : Int) =>
    foldChoices (fun gamma a => inner eta gamma axis a) s.domains [] z
  have hm (eta : List Int) (he : eta ∈ adviceVectors s.domains)
      (axis : Nat) (ha : axis < s.width) (z : Int) :
      (middle eta axis z).natAbs ≤ z.natAbs+D*(V*C) := by
    apply foldChoices_natAbs_growth
    intro gamma hg a
    exact hi eta he gamma hg axis ha a
  let outer := fun (eta : List Int) (z : Int) =>
    (List.range s.width).foldl (fun a axis => middle eta axis a) z
  have ho (eta : List Int) (he : eta ∈ adviceVectors s.domains) (z : Int) :
      (outer eta z).natAbs ≤ z.natAbs+s.width*(D*(V*C)) := by
    have hh := foldl_natAbs_growth (List.range s.width)
      (fun a axis => middle eta axis a) z (D*(V*C))
      (fun axis ha a => hm eta he axis (List.mem_range.mp ha) a)
    simpa [outer] using hh
  have hh := foldChoices_natAbs_growth s.domains outer 0
    (s.width*(D*(V*C))) ho
  change (countScheme s cap).natAbs ≤ _ at hh
  calc
    _ ≤ (0 : Int).natAbs+D*(s.width*(D*(V*C))) := hh
    _ = _ := by simp only [Int.natAbs_zero,Nat.zero_add]; change D*(s.width*(D*(V*C))) = D^2*V*s.width*C; ring

/-- Concrete decoder mass on exactly the enumerated advice domain, at
the actual prepared incidence. This is the interface needed by the
contraction envelope, not a bound on nonexistent incidence slots. -/
theorem enumerated_prepare_linear_mass (p : Placement) (d : Nat) (f : Formula)
    (eta : List Int) (he : eta ∈ adviceVectors (hintDomains (prepare p d f)))
    (i : Incidence) (hi : i ∈ (prepare p d f).incidences)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (B : Nat)
    (hb : ∀ block ∈ copies p, block.length ≤ B) :
    coefficientMass (schemeLinearPart (preparedView (prepare p d f))
      (unpack (prepare p d f).keys.length (prepare p d f).blocks.length eta)
      axis remote i x) ≤ 2^i.mask.length*(B+B) := by
  have hr := enumerated_advice_row_bound (prepare p d f) eta he B i.copy
    (by exact hb)
  have hm := prepare_linear_mass p d f _ i hi axis remote x B hr
  exact hm.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (prepare_terms_length_le p d f i hi B hb) B))

#print axioms foldl_natAbs_growth
#print axioms adviceVectors_card
#print axioms foldChoices_natAbs_growth
#print axioms foldMasks_natAbs_growth
#print axioms countScheme_natAbs_le
#print axioms enumerated_prepare_linear_mass
end GIR.Complexity
