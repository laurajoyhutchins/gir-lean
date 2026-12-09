import GIR.Complexity.Enumeration.MaskBound
import GIR.RobustRetrieval.RobustRetrievalPacket
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Count the actual nested loop domains of countWithScheme. These receipts
replace only the contraction callback with a charge; they do not claim
that one callback or one cluster assignment takes constant machine time.
The weighted receipt accounts for all cluster word visits, including
rejected local checks. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def domainCard (ds : List (List α)) : Nat := (ds.map List.length).prod

private theorem foldl_charge_sum (xs : List α) (cost : α → Nat) (z : Nat) :
    xs.foldl (fun acc x => acc + cost x) z = z + (xs.map cost).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem foldChoices_charge (ds : List (List α)) (prefixRev : List α)
    (z c : Nat) :
    foldChoices (fun _ a => a+c) ds prefixRev z = z+domainCard ds*c := by
  induction ds generalizing prefixRev z with
  | nil => simp [foldChoices,domainCard]
  | cons dom ds ih =>
    simp only [foldChoices]
    have he : (fun (a : Nat) (v : α) =>
        foldChoices (fun _ b => b+c) ds (v::prefixRev) a) =
        fun a _ => a+domainCard ds*c := by
      funext a v
      exact ih (v::prefixRev) a
    rw [he,foldl_charge_sum,sum_const]
    simp [domainCard,Nat.mul_assoc]

theorem foldMasks_charge (n cap : Nat) (prefixRev : Mask) (z c : Nat) :
    foldMasks (fun _ a => a+c) n cap prefixRev z =
      z+maskLeafCount n cap*c := by
  induction n generalizing cap prefixRev z with
  | zero => simp [foldMasks,maskLeafCount]
  | succ n ih =>
    by_cases hc : cap = 0
    · simp [foldMasks,maskLeafCount,ih,hc]
    · simp [foldMasks,maskLeafCount,ih,hc,Nat.add_mul,Nat.add_assoc]

/-- Same nested traversal as countWithScheme, with a fixed per-axis charge in
place of the expensive callback. This exposes exact multiplicity and
does not enumerate a different family of masks or advice vectors. -/
def schemeVisitCharge (s : Scheme I H) (cap : Nat) (cost : Nat → Nat) : Nat :=
  foldChoices (fun _ total =>
    (List.range s.width).foldl (fun total axis =>
      foldChoices (fun _ total =>
        foldMasks (fun _ total => total+cost axis) s.incidences.length cap [] total)
        s.domains [] total) total) s.domains [] 0

theorem schemeVisitCharge_exact (s : Scheme I H) (cap : Nat) (cost : Nat → Nat) :
    schemeVisitCharge s cap cost =
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap *
        ((List.range s.width).map cost).sum := by
  let D := domainCard s.domains
  let V := maskLeafCount s.incidences.length cap
  have hg (axis z : Nat) :
      foldChoices (fun (_ : List Int) total =>
        foldMasks (fun _ total => total+cost axis) s.incidences.length cap [] total)
        s.domains [] z = z+D*(V*cost axis) := by
    have he : (fun (_ : List Int) (total : Nat) =>
        foldMasks (fun _ total => total+cost axis) s.incidences.length cap [] total) =
        fun _ total => total+V*cost axis := by
      funext w total
      exact foldMasks_charge _ _ _ _ _
    rw [he,foldChoices_charge]
  have ha (xs : List Nat) (z : Nat) :
      xs.foldl (fun total axis =>
        foldChoices (fun (_ : List Int) total =>
          foldMasks (fun _ total => total+cost axis) s.incidences.length cap [] total)
          s.domains [] total) z = z+D*V*(xs.map cost).sum := by
    induction xs generalizing z with
    | nil => simp
    | cons axis xs ih =>
      rw [List.foldl_cons,hg,ih]
      simp only [List.map_cons,List.sum_cons]
      ring
  unfold schemeVisitCharge
  have he : (fun (_ : List Int) (total : Nat) =>
      (List.range s.width).foldl (fun total axis =>
        foldChoices (fun (_ : List Int) total =>
          foldMasks (fun _ total => total+cost axis) s.incidences.length cap [] total)
          s.domains [] total) total) =
      fun _ total => total+D*V*((List.range s.width).map cost).sum := by
    funext w total
    exact ha _ _
  rw [he,foldChoices_charge]
  change 0+D*(D*V*((List.range s.width).map cost).sum) =
    D^2*V*((List.range s.width).map cost).sum
  ring

theorem schemeContractionVisits_exact (s : Scheme I H) (cap : Nat) :
    schemeVisitCharge s cap (fun _ => 1) =
      domainCard s.domains^2 * maskLeafCount s.incidences.length cap * s.width := by
  rw [schemeVisitCharge_exact,sum_const]
  simp

/-- Physical length of the assignment list in the actual schemeClusterSum,
not the number of accepted assignments. -/
def clusterVariableCount (s : Scheme I H) (axis color : Nat) : Nat :=
  ((List.range s.variables.length).filter fun j => (s.variables[j]!)[axis]! == color).length

def clusterAssignmentVisits (s : Scheme I H) (axis : Nat) : Nat :=
  ((List.range s.colors).map fun color => (words (clusterVariableCount s axis color)).length).sum

theorem clusterAssignmentVisits_eq (s : Scheme I H) (axis : Nat) :
    clusterAssignmentVisits s axis =
      ((List.range s.colors).map fun color => 2^clusterVariableCount s axis color).sum := by
  simp [clusterAssignmentVisits,words_length]

private theorem sum_charge_le (xs : List α) (c : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, c x ≤ B) : (xs.map c).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem clusterAssignmentVisits_le (s : Scheme I H) (axis B : Nat)
    (h : ∀ color < s.colors, clusterVariableCount s axis color ≤ B) :
    clusterAssignmentVisits s axis ≤ s.colors*2^B := by
  rw [clusterAssignmentVisits_eq]
  have he := sum_charge_le (List.range s.colors)
    (fun color => 2^clusterVariableCount s axis color) (2^B)
    (fun color hc => Nat.pow_le_pow_right (by decide : 0 < 2) (h color (List.mem_range.mp hc)))
  simpa using he

/-- All cluster assignment callbacks across the actual advice/axis/mask
nest. The concrete advice and balance budgets are separate inputs; neither
is an assumed per-operation machine cost. -/
theorem schemeClusterVisits_le (s : Scheme I H) (cap A B : Nat)
    (hA : domainCard s.domains ≤ A)
    (hB : ∀ axis < s.width, ∀ color < s.colors, clusterVariableCount s axis color ≤ B) :
    schemeVisitCharge s cap (clusterAssignmentVisits s) ≤
      A^2 * maskLeafCount s.incidences.length cap * (s.width*(s.colors*2^B)) := by
  rw [schemeVisitCharge_exact]
  have hsum := sum_charge_le (List.range s.width) (clusterAssignmentVisits s)
    (s.colors*2^B) (fun axis ha => clusterAssignmentVisits_le s axis B (hB axis (List.mem_range.mp ha)))
  rw [List.length_range] at hsum
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 2)) hsum

/-- Padding the mask width only enlarges the number of visits. This
permits the schedule to use the upper bound D=3*N even when E<cap. -/
theorem maskLeafCount_width_mono (E D cap : Nat) (h : E ≤ D) :
    maskLeafCount E cap ≤ maskLeafCount D cap := by
  induction h with
  | refl => exact le_rfl
  | @step D h ih =>
    apply ih.trans
    simp only [maskLeafCount]
    omega

theorem maskLeafCount_padded_rate (E D r : Nat) (hE : E ≤ D)
    (hD : 0 < D) (hr : 0 < r) :
    (maskLeafCount E (D/r) : ℝ) ≤
      ((D/r : Nat) + 1 : ℝ) * (4*(r : ℝ))^((D : ℝ)/(r : ℝ)) := by
  let q : ℝ := (D : ℝ)/(r : ℝ)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq : 0 < q := div_pos hD' hr'
  have hqD : q ≤ (D : ℝ) := by
    dsimp [q]
    apply (div_le_iff₀ hr').mpr
    have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hc : ((D/r : Nat) : ℝ) ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hr').mpr
    exact_mod_cast Nat.div_mul_le_self D r
  have hmon : (maskLeafCount E (D/r) : ℝ) ≤ maskLeafCount D (D/r) := by
    exact_mod_cast maskLeafCount_width_mono E D (D/r) hE
  have he : 4*(D : ℝ)/q = 4*(r : ℝ) := by
    dsimp [q]
    field_simp
  exact hmon.trans (by simpa only [he,q] using maskLeafCount_rpow_le D (D/r) hq hqD hc)

#print axioms foldChoices_charge
#print axioms foldMasks_charge
#print axioms schemeVisitCharge_exact
#print axioms schemeContractionVisits_exact
#print axioms clusterAssignmentVisits_eq
#print axioms clusterAssignmentVisits_le
#print axioms schemeClusterVisits_le
#print axioms maskLeafCount_width_mono
#print axioms maskLeafCount_padded_rate
end GIR.Complexity
