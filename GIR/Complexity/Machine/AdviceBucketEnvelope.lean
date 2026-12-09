import GIR.Complexity.Machine.AdviceConstant
import GIR.Complexity.Representation.SignedTotals

/-! Exact two-bucket refinement of the ordered advice scan. Bounding only
its signed difference would not bound physical bucket widths. -/
namespace GIR.Complexity.AdviceBucketEnvelope
open GIR.RobustRetrieval
open AdviceConstant (contribution mass)

def step (s : Mask) (a : SignedTotals) (e : Mask × Int) : SignedTotals :=
  if subset e.1 s then a.addInt (AdviceConstant.paritySign e.1 e.2) else a

def scan (s : Mask) (a : SignedTotals) (entries : List (Mask × Int)) : SignedTotals :=
  entries.foldl (step s) a

theorem step_eq (s : Mask) (a : SignedTotals) (e : Mask × Int) :
    step s a e = a.addInt (contribution s e.1 e.2) := by
  cases h : subset e.1 s
  · simp [step, contribution, h, SignedTotals.addInt, SignedTotals.push]
  · simp [step, contribution, h]

/-- The physical guard and XOR sign flip implement the same bucket step.
    The zero magnitude case is independent of the sign. -/
theorem step_push (s u : Mask) (a : SignedTotals) (z : Int)
    (h : subset u s = true) :
    step s a (u,z) = a.push (Bool.xor (decide (z < 0))
      (decide (weight u % 2 ≠ 0))) z.natAbs := by
  by_cases ho : weight u % 2 = 0
  · simp [step, h, AdviceConstant.paritySign, ho, SignedTotals.addInt]
  · cases z with
    | ofNat n =>
      cases n with
      | zero => simp [step, h, AdviceConstant.paritySign, ho, SignedTotals.addInt, SignedTotals.push]
      | succ n => have hn : ¬ (↑n : Int) + 1 < 0 := by omega
                  simp [step, h, AdviceConstant.paritySign, ho, SignedTotals.addInt, hn]
    | negSucc n => have hn : ¬ (↑n : Int) + 1 < 0 := by omega
                   simp [step, h, AdviceConstant.paritySign, ho, SignedTotals.addInt, hn]
                   congr 1

theorem step_mass (s : Mask) (a : SignedTotals) (e : Mask × Int) :
    (step s a e).positive + (step s a e).negative =
      a.positive + a.negative + (contribution s e.1 e.2).natAbs := by
  rw [step_eq]
  exact SignedTotals.push_mass a _ _

theorem scan_value (s : Mask) (a : SignedTotals) (entries : List (Mask × Int)) :
    (scan s a entries).value = AdviceConstant.accumulate s a.value entries := by
  induction entries generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (scan s (step s a e) es).value =
      AdviceConstant.accumulate s (a.value + contribution s e.1 e.2) es
    rw [ih, step_eq, SignedTotals.addInt_value]

theorem scan_mass_exact (s : Mask) (a : SignedTotals) (entries : List (Mask × Int)) :
    (scan s a entries).positive + (scan s a entries).negative =
      a.positive + a.negative + (entries.map (fun e => (contribution s e.1 e.2).natAbs)).sum := by
  induction entries generalizing a with
  | nil => simp [scan]
  | cons e es ih =>
    change (scan s (step s a e) es).positive + (scan s (step s a e) es).negative = _
    rw [ih, step_mass]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem scan_mass (s : Mask) (a : SignedTotals) (entries : List (Mask × Int)) :
    (scan s a entries).positive + (scan s a entries).negative ≤
      a.positive + a.negative + mass entries := by
  induction entries generalizing a with
  | nil => simp [scan, mass]
  | cons e es ih =>
    change (scan s (step s a e) es).positive + (scan s (step s a e) es).negative ≤ _
    have h := ih (step s a e)
    have h' := step_mass s a e
    have h'' := AdviceConstant.contribution_mass s e.1 e.2
    simp only [mass, List.map_cons, List.sum_cons] at h ⊢
    omega

theorem prefix_mass (s : Mask) (a : SignedTotals) (entries : List (Mask × Int)) (r : Nat) :
    (scan s a (entries.take r)).positive + (scan s a (entries.take r)).negative ≤
      a.positive + a.negative + mass entries := by
  have h := scan_mass s a (entries.take r)
  have h' := AdviceConstant.mass_take_le entries r
  omega

/-- The remaining mass is a consumable resource, rather than a fixed
    per-record invariant which would permit arbitrary repeated additions. -/
theorem remaining_step (s : Mask) (a : SignedTotals) (e : Mask × Int)
    (es : List (Mask × Int)) :
    (step s a e).positive + (step s a e).negative + mass es ≤
      a.positive + a.negative + mass (e::es) := by
  have h := step_mass s a e
  have h' := AdviceConstant.contribution_mass s e.1 e.2
  simp only [mass, List.map_cons, List.sum_cons] at h ⊢
  omega

theorem remaining_prefix (s : Mask) (a : SignedTotals)
    (entries : List (Mask × Int)) (r : Nat) :
    (scan s a (entries.take r)).positive + (scan s a (entries.take r)).negative +
      mass (entries.drop r) ≤ a.positive + a.negative + mass entries := by
  induction r generalizing a entries with
  | zero => simp [scan]
  | succ r ih =>
    cases entries with
    | nil => simp [scan, mass]
    | cons e es =>
      change (scan s (step s a e) (es.take r)).positive +
        (scan s (step s a e) (es.take r)).negative + mass (es.drop r) ≤ _
      exact Nat.le_trans (ih (step s a e) es) (remaining_step s a e es)

theorem head_admission (a : SignedTotals) (e : Mask × Int)
    (es : List (Mask × Int)) (B : Nat)
    (h : a.positive + a.negative + mass (e::es) ≤ 2^B) :
    a.positive + a.negative ≤ 2^B ∧ e.2.natAbs ≤ 2^B := by
  simp only [mass, List.map_cons, List.sum_cons] at h
  omega

/-- A single global mass admission controls both bucket magnitudes at every
prefix, even if their signed difference is zero. -/
theorem prefix_bound (s : Mask) (a : SignedTotals) (entries : List (Mask × Int))
    (r B : Nat) (h : a.positive + a.negative + mass entries < 2^B) :
    (scan s a (entries.take r)).positive < 2^B ∧
      (scan s a (entries.take r)).negative < 2^B := by
  have hm := prefix_mass s a entries r
  omega

theorem exact (s : Mask) (d : Nat) (vs : List Int)
    (hl : (hintKeys s.length d).length = vs.length) :
    (scan s ⟨0,0⟩ ((hintKeys s.length d).zip vs)).value =
      GIR.Linear.constant s d (lookup (hintKeys s.length d) vs) := by
  rw [scan_value]
  exact AdviceConstant.accumulate_exact s d vs hl

example : scan [true] ⟨0,0⟩ [([false],128),([true],128)] = ⟨128,128⟩ := by decide
example : scan [false] ⟨0,0⟩ [([true],128),([false],-3)] = ⟨0,3⟩ := by decide

#print axioms step_eq
#print axioms step_push
#print axioms step_mass
#print axioms scan_value
#print axioms scan_mass_exact
#print axioms scan_mass
#print axioms prefix_mass
#print axioms remaining_step
#print axioms remaining_prefix
#print axioms head_admission
#print axioms prefix_bound
#print axioms exact
end GIR.Complexity.AdviceBucketEnvelope
