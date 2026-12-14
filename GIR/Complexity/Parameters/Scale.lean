import GIR.Foundations.RetrievalParameters
import Mathlib.Order.Monotone.Basic

/-! Bounded binary search over a monotone logarithmic resource budget.
The lower endpoint zero is a sentinel; the upper endpoint is exclusive. -/
namespace GIR.Complexity
open GIR.RobustRetrieval

def budgetStep (budget : Nat → Nat) (L : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1+1 < p.2 then
    let m := (p.1+p.2)/2
    if 2*budget (min L m) ≤ L then (m,p.2) else (p.1,m)
  else p

def budgetSearchRounds (L : Nat) : Nat := L.log2+1

def budgetSearch (budget : Nat → Nat) (L : Nat) : Nat × Nat :=
  (List.replicate (budgetSearchRounds L) ()).foldl
    (fun p _ => budgetStep budget L p) (0,L+1)

/-- Largest feasible scale in the logarithmic input range, with fallback 3. -/
def selectBudget (budget : Nat → Nat) (L : Nat) : Nat :=
  max 3 (budgetSearch budget L).1

/-- Every step narrows its interval, even on a nonmonotone budget. -/
theorem budgetStep_bounds (budget : Nat → Nat) (L : Nat) (p : Nat × Nat)
    (hp : p.1 < p.2) :
    p.1 ≤ (budgetStep budget L p).1 ∧
    (budgetStep budget L p).1 < (budgetStep budget L p).2 ∧
    (budgetStep budget L p).2 ≤ p.2 := by
  rcases p with ⟨lo,hi⟩
  unfold budgetStep
  dsimp only at hp ⊢
  split
  · rename_i h
    try dsimp only
    split <;> (try dsimp only) <;> omega
  · omega

theorem budgetFold_bounds (budget : Nat → Nat) (L : Nat) (xs : List Unit)
    (p : Nat × Nat) (hp : p.1 < p.2) :
    let out := xs.foldl (fun p _ => budgetStep budget L p) p
    p.1 ≤ out.1 ∧ out.1 < out.2 ∧ out.2 ≤ p.2 := by
  induction xs generalizing p with
  | nil => exact ⟨le_rfl,hp,le_rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hlo,hm,hhi⟩ := budgetStep_bounds budget L p hp
    obtain ⟨ha,hb,hc⟩ := ih (budgetStep budget L p) hm
    exact ⟨hlo.trans ha,hb,hc.trans hhi⟩

/-- Sound bracket: the lower endpoint is feasible or zero, and no
feasible candidate in the original range lies above the bracket. -/
def BudgetBracket (budget : Nat → Nat) (L : Nat) (p : Nat × Nat) : Prop :=
  p.1 < p.2 ∧ p.2 ≤ L+1 ∧
  (p.1 = 0 ∨ 2*budget p.1 ≤ L) ∧
  ∀ x ≤ L, 2*budget x ≤ L → x < p.2

theorem budgetStep_bracket (budget : Nat → Nat) (hmono : Monotone budget)
    (L : Nat) (p : Nat × Nat) (hp : BudgetBracket budget L p) :
    BudgetBracket budget L (budgetStep budget L p) := by
  rcases p with ⟨lo,hi⟩
  obtain ⟨hlt,hhi,hlo,hmax⟩ := hp
  unfold budgetStep
  dsimp only at hlt hhi hlo hmax ⊢
  split
  · rename_i hgap
    try dsimp only
    have hmid : (lo+hi)/2 ≤ L := by omega
    rw [Nat.min_eq_right hmid]
    split
    · rename_i hm
      exact ⟨by omega,hhi,Or.inr hm,hmax⟩
    · rename_i hm
      refine ⟨by omega,by omega,hlo,?_⟩
      intro x hx hgood
      by_contra hn
      have hle := Nat.mul_le_mul_left 2 (hmono (show (lo+hi)/2 ≤ x by omega))
      omega
  · exact ⟨hlt,hhi,hlo,hmax⟩

/-- One step halves a nonterminal interval (rounding up).
A fixed logarithmic number of rounds therefore leaves exactly one candidate. -/
theorem budgetStep_width (budget : Nat → Nat) (L r : Nat) (p : Nat × Nat)
    (hp : p.1 < p.2) (hw : p.2-p.1 ≤ 2^(r+1)) :
    (budgetStep budget L p).2-(budgetStep budget L p).1 ≤ 2^r := by
  rcases p with ⟨lo,hi⟩
  have hpos := Nat.two_pow_pos r
  rw [Nat.pow_succ] at hw
  unfold budgetStep
  dsimp only at hp hw ⊢
  split
  · try dsimp only
    split <;> (try dsimp only) <;> omega
  · omega

theorem budgetRounds_spec (budget : Nat → Nat) (hmono : Monotone budget)
    (L r : Nat) (p : Nat × Nat) (hp : BudgetBracket budget L p)
    (hw : p.2-p.1 ≤ 2^r) :
    let out := (List.replicate r ()).foldl (fun p _ => budgetStep budget L p) p
    BudgetBracket budget L out ∧ out.2 = out.1+1 := by
  induction r generalizing p with
  | zero =>
    change BudgetBracket budget L p ∧ p.2 = p.1+1
    have h := hp.1
    simp only [Nat.pow_zero] at hw
    exact ⟨hp,by omega⟩
  | succ r ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih (budgetStep budget L p)
      (budgetStep_bracket budget hmono L p hp)
      (budgetStep_width budget L r p hp.1 hw)

theorem budgetSearch_spec (budget : Nat → Nat) (hmono : Monotone budget) (L : Nat) :
    BudgetBracket budget L (budgetSearch budget L) ∧
      (budgetSearch budget L).2 = (budgetSearch budget L).1+1 := by
  apply budgetRounds_spec budget hmono L (budgetSearchRounds L) (0,L+1)
  · exact ⟨by omega,le_rfl,Or.inl rfl,fun x hx _ => by omega⟩
  · change L+1-0 ≤ 2^(L.log2+1)
    by_cases h : L = 0
    · simp [h]
    · have hlt := (Nat.log2_lt h).1 (Nat.lt_succ_self L.log2)
      omega

theorem selectBudget_ge (budget : Nat → Nat) (L : Nat) : 3 ≤ selectBudget budget L :=
  Nat.le_max_left _ _

theorem selectBudget_maximal (budget : Nat → Nat) (hmono : Monotone budget) (L s : Nat)
    (hs : s ≤ L) (hb : 2*budget s ≤ L) : s ≤ selectBudget budget L := by
  obtain ⟨hp,he⟩ := budgetSearch_spec budget hmono L
  have hh := hp.2.2.2 s hs hb
  exact (show s ≤ (budgetSearch budget L).1 by omega).trans (Nat.le_max_right _ _)

theorem selectBudget_le (budget : Nat → Nat) (L : Nat) :
    selectBudget budget L ≤ max 3 L := by
  have h := budgetFold_bounds budget L (List.replicate (budgetSearchRounds L) ()) (0,L+1) (by omega)
  change 0 ≤ (budgetSearch budget L).1 ∧
    (budgetSearch budget L).1 < (budgetSearch budget L).2 ∧
    (budgetSearch budget L).2 ≤ L+1 at h
  exact Nat.max_le.2 ⟨Nat.le_max_left _ _,
    (show (budgetSearch budget L).1 ≤ L by omega).trans (Nat.le_max_right _ _)⟩

theorem selectBudget_admissible (budget : Nat → Nat) (hmono : Monotone budget) (L : Nat)
    (hmin : 2*budget 3 ≤ L) : 2*budget (selectBudget budget L) ≤ L := by
  obtain ⟨hp,_⟩ := budgetSearch_spec budget hmono L
  rcases Nat.le_total (budgetSearch budget L).1 3 with h | h
  · simpa only [selectBudget,Nat.max_eq_left h] using hmin
  · rw [selectBudget,Nat.max_eq_right h]
    rcases hp.2.2.1 with he | he
    · omega
    · exact he

/-- Monotonicity without relying on a particular library alias. -/
private theorem log2_mono : Monotone Nat.log2 := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).2 ((Nat.log2_self_le ha).trans hab)

theorem universalK_mono : Monotone universalK := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha,universalK,widthForGap]
  · have hm : retrievalGap a ≤ retrievalGap b :=
      retrievalGap_minimal a _ (retrievalGap_pos b)
        (gapFits_of_le a b _ (by omega) hab (retrievalGap_admissible b))
    unfold universalK widthForGap
    exact Nat.mul_le_mul hab hm

/-- Logarithmic upper envelope from the actual placement certificate:
slack(g,k) ≤ 16*g^(8*k) for the scheduled parameters. Using log2(g)+1 avoids computing g^k. -/
def placementSlackExponent (s : Nat) : Nat :=
  4+8*universalK (4*s^5)*((s^5).log2+1)

theorem placementSlackExponent_mono : Monotone placementSlackExponent := by
  intro a b hab
  have hr : a^5 ≤ b^5 := Nat.pow_le_pow_left hab _
  have hk := universalK_mono (Nat.mul_le_mul_left 4 hr)
  unfold placementSlackExponent
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk)
    (Nat.add_le_add_right (log2_mono hr) 1)) 4

/-- Joint resource predicate in the original ambient dimension.
Keeping this as a single predicate avoids an independent schedule for k. -/
def jointParameterFits (n s m : Nat) : Prop :=
  3 ≤ s ∧ 0 < m ∧ gapFits (4*s^5) m ∧
    2*(4+8*widthForGap (4*s^5) m*((s^5).log2+1)) ≤ (n+2).log2

theorem jointParameterFits_iff (n s : Nat) (hs : 3 ≤ s) :
    (∃ m, jointParameterFits n s m) ↔
      2*placementSlackExponent s ≤ (n+2).log2 := by
  constructor
  · rintro ⟨m,_,hm,hfit,hplace⟩
    have hmin := retrievalGap_minimal (4*s^5) m hm hfit
    have hw := Nat.mul_le_mul_left (4*s^5) hmin
    unfold placementSlackExponent universalK widthForGap
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hw)) 4)).trans hplace
  · intro h
    exact ⟨retrievalGap (4*s^5),hs,retrievalGap_pos _,
      retrievalGap_admissible _,h⟩

/-- The largest feasible gap allowed by the ambient placement allowance.
This is diagnostic; the optimizer uses the proven minimal gap to avoid
repeating the retrieval search for every feasible width. -/
def ambientGapCapacity (n s : Nat) : Nat :=
  ((n+2).log2-8)/(16*(4*s^5)*((s^5).log2+1))

/-- Lower placement budget for every positive gap. -/
def placementBudgetFloor (s : Nat) : Nat :=
  4+8*(4*s^5)*((s^5).log2+1)

theorem placementBudgetFloor_le (s : Nat) :
    placementBudgetFloor s ≤ placementSlackExponent s := by
  have hm := retrievalGap_pos (4*s^5)
  have hk : 4*s^5 ≤ universalK (4*s^5) := by
    unfold universalK widthForGap
    exact Nat.le_mul_of_pos_right _ hm
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hk)) 4

/-- Cap the resource calculation at the first infeasible integer budget.
A cheap floor rejects impossible scales without constructing any powers. -/
def ambientPlacementBudget (L s : Nat) : Nat :=
  let cap := L/2+1
  if cap ≤ placementBudgetFloor s then cap
  else min cap (placementSlackExponent s)

theorem ambientPlacementBudget_eq (L s : Nat) :
    ambientPlacementBudget L s = min (L/2+1) (placementSlackExponent s) := by
  unfold ambientPlacementBudget
  split
  · rename_i h
    rw [Nat.min_eq_left (h.trans (placementBudgetFloor_le s))]
  · rfl

theorem ambientPlacementBudget_mono (L : Nat) : Monotone (ambientPlacementBudget L) := by
  intro a b hab
  rw [ambientPlacementBudget_eq,ambientPlacementBudget_eq]
  exact min_le_min_left _ (placementSlackExponent_mono hab)

theorem ambientPlacementBudget_fits (L s : Nat) :
    2*ambientPlacementBudget L s ≤ L ↔ 2*placementSlackExponent s ≤ L := by
  rw [ambientPlacementBudget_eq]
  rcases Nat.le_total (placementSlackExponent s) (L/2+1) with h | h
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left h]
    omega

def scheduleScale (n : Nat) : Nat :=
  let L := (n+2).log2
  selectBudget (ambientPlacementBudget L) L

theorem scheduleScale_maximal (n s : Nat) (hs : s ≤ (n+2).log2)
    (h : 2*placementSlackExponent s ≤ (n+2).log2) : s ≤ scheduleScale n :=
  selectBudget_maximal _ (ambientPlacementBudget_mono _) _ _ hs
    ((ambientPlacementBudget_fits _ _).2 h)

theorem scheduleScale_ge (n : Nat) : 3 ≤ scheduleScale n :=
  selectBudget_ge _ _

theorem scheduleScale_le_log (n : Nat) : scheduleScale n ≤ max 3 (n+2).log2 :=
  selectBudget_le _ _

theorem scheduleScale_admissible (n : Nat)
    (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    2*placementSlackExponent (scheduleScale n) ≤ (n+2).log2 :=
  (ambientPlacementBudget_fits _ _).1
    (selectBudget_admissible _ (ambientPlacementBudget_mono _) _
      ((ambientPlacementBudget_fits _ _).2 h))

/-- Lexicographic optimality over the original ambient search range:
maximize scale, then minimize gap. -/
theorem scheduled_joint_maximal (n s m : Nat) (hs : s ≤ (n+2).log2)
    (h : jointParameterFits n s m) : s ≤ scheduleScale n :=
  scheduleScale_maximal n s hs
    ((jointParameterFits_iff n s h.1).1 ⟨m,h⟩)

theorem scheduled_joint_admissible (n : Nat)
    (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    jointParameterFits n (scheduleScale n)
      (retrievalGap (4*(scheduleScale n)^5)) :=
  ⟨scheduleScale_ge n,retrievalGap_pos _,retrievalGap_admissible _,
    scheduleScale_admissible n h⟩

#print axioms ambientPlacementBudget_fits
#print axioms scheduleScale_maximal
#print axioms jointParameterFits_iff
#print axioms scheduled_joint_maximal
#print axioms scheduled_joint_admissible
#print axioms placementSlackExponent_mono
#print axioms budgetSearch_spec
#print axioms selectBudget_maximal
#print axioms selectBudget_admissible
#print axioms scheduleScale_admissible
end GIR.Complexity
