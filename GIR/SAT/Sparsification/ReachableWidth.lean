import GIR.SAT.Sparsification.VisitTransfer
import GIR.SAT.Sparsification.Totality

/-! # Reachable-width callback completeness

A width-three terminal service need not count terminal formulas of arbitrary
width. Reuse the source descendant invariant to restrict completeness to
the actual reachable formulas, preserving the existing executable DFS.
No exhaustive fallback, change in selector, or new choice oracle is used.
-/
namespace GIR.SAT.Sparsification.Traversal

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open OAI.Algorithms.SubexponentialSAT.SAT
open DisjointBranch SparseCountProgram

variable {n : Nat}

/-- Completeness only on the width class accepted by the leaf service. -/
def CompleteAtWidth (M k : Nat) (leaf : CNF (Fin n) → Option Nat) : Prop :=
  ∀ F, WidthAtMost k F → SparsePriority.select F M = none →
    leaf F = some (count F)

private theorem initial_descendants (F : CNF (Fin n)) (M : Nat) :
    ∀ e ∈ (initial F).pending, Descendant M F e.depth e.formula := by
  intro e he
  simp only [initial, List.mem_singleton] at he
  subst e
  exact .root

/-- The existing step only demands completeness at a terminal descendant. -/
theorem stepRun_complete_reachable (M k : Nat) (leaf : CNF (Fin n) → Option Nat)
    (hc : CompleteAtWidth M k leaf) (root : CNF (Fin n))
    (hw : WidthAtMost k root) (s : State n)
    (hd : ∀ e ∈ s.pending, Descendant M root e.depth e.formula) :
    stepRun M leaf s = some (step M s) := by
  rcases s with ⟨pending,total⟩
  cases pending with
  | nil => rfl
  | cons node rest =>
    have hn : Descendant M root node.depth node.formula := hd node (by simp)
    cases he : SparsePriority.select node.formula M with
    | none => simp [stepRun, step, he, hc node.formula (hn.widthAtMost hw) he]
    | some p => rcases p with ⟨c,H⟩; simp [stepRun, step, he]

/-- A sufficient potential bound certifies non-refusal for the unchanged
executable DFS, provided the callback is complete on the input width. -/
theorem runFuel_complete_reachable (M k : Nat) (hM : 2 ≤ M)
    (leaf : CNF (Fin n) → Option Nat) (hc : CompleteAtWidth M k leaf)
    (root : CNF (Fin n)) (hw : WidthAtMost k root)
    (fuel : Nat) (s : State n)
    (hd : ∀ e ∈ s.pending, Descendant M root e.depth e.formula)
    (hf : potential s ≤ fuel) :
    runFuel M leaf fuel s = some (mass s) := by
  induction fuel generalizing s with
  | zero =>
    cases hp : s.pending with
    | nil => simp [runFuel, hp, mass]
    | cons node rest =>
      have hpos : 0 < 3 ^ SunflowerBranch.literalMass node.formula := by positivity
      simp only [potential, hp, List.map_cons, List.sum_cons] at hf
      omega
  | succ fuel ih =>
    cases hp : s.pending with
    | nil => simp [runFuel, hp, mass]
    | cons node rest =>
      have hne : s.pending ≠ [] := by simp [hp]
      have hlt := potential_step_lt M s hM hne
      have hb : potential (step M s) ≤ fuel := by omega
      have hs := stepRun_complete_reachable M k leaf hc root hw s hd
      have hn := step_descendant M root s hd
      simpa [runFuel, hp, hs, mass_step] using ih (step M s) hn hb

theorem countRun_complete_at_width (M k : Nat) (hM : 2 ≤ M)
    (leaf : CNF (Fin n) → Option Nat) (hc : CompleteAtWidth M k leaf)
    (F : CNF (Fin n)) (hw : WidthAtMost k F) (fuel : Nat)
    (hf : potential (initial (normalize F)) ≤ fuel) :
    countGeographicWithParameters M fuel leaf F = some (count F) := by
  have hn := widthAtMost_of_subset (normalize_subset F) hw
  unfold countGeographicWithParameters
  simpa [mass_initial, count_normalize] using
    runFuel_complete_reachable M k hM leaf hc (normalize F) hn fuel
      (initial (normalize F)) (initial_descendants (normalize F) M) hf

/-- The actual sharp finished-run certificate transfers to the executable
callback traversal with only reachable-width completeness. -/
theorem runFuel_of_finished_reachable (M k : Nat)
    (leaf : CNF (Fin n) → Option Nat) (hc : CompleteAtWidth M k leaf)
    (root : CNF (Fin n)) (hw : WidthAtMost k root)
    (fuel : Nat) (s : State n)
    (hd : ∀ e ∈ s.pending, Descendant M root e.depth e.formula)
    (h : (run M fuel s).pending = []) :
    runFuel M leaf fuel s = some (run M fuel s).total := by
  induction fuel generalizing s with
  | zero =>
    change s.pending = [] at h
    simp [runFuel, run, h]
  | succ fuel ih =>
    cases hp : s.pending with
    | nil =>
      rw [run_of_empty M (fuel + 1) s hp]
      simp [runFuel, hp]
    | cons node rest =>
      have hr : run M fuel (step M s) = run M (fuel + 1) s :=
        (run_succ_start M fuel s).symm
      have h' : (run M fuel (step M s)).pending = [] := by rw [hr]; exact h
      have hs := stepRun_complete_reachable M k leaf hc root hw s hd
      have hn := step_descendant M root s hd
      simpa [runFuel, hp, hs, hr] using ih (step M s) hn h'

theorem exists_width_callback_finished_visit_bound
    (F : RawCNF n) (k : Nat) (σ : ℚ)
    (hk : 2 ≤ k) (hσ : 0 < σ) (hwidth : ∀ C ∈ F, C.length ≤ k)
    (leaf : CNF (Fin n) → Option Nat)
    (hc : CompleteAtWidth (SparseBudget.chooseForSigma k σ hσ) k leaf) :
    ∃ t : Nat,
      runFuel (SparseBudget.chooseForSigma k σ hσ) leaf t
        (initial (normalize (ExecCNF.formulaSet F))) = some (rawCount F) ∧
      (t : ℝ) ≤
        ((SparseCharging.depthConstant k (SparseBudget.chooseForSigma k σ hσ) * n + 1 : Nat) : ℝ) ^ 2 *
          (2 : ℝ) ^ ((σ : ℝ) * n) := by
  obtain ⟨t, ht, hb⟩ := exists_normalized_finished_visit_bound F k σ hk hσ hwidth
  refine ⟨t, ?_, hb⟩
  have hf : (run (SparseBudget.chooseForSigma k σ hσ) t
      (initial (normalize (ExecCNF.formulaSet F)))).pending = [] := by rw [ht]
  have hw := widthAtMost_of_subset (normalize_subset (ExecCNF.formulaSet F))
    (formulaSet_width_le F hwidth)
  have he := runFuel_of_finished_reachable (SparseBudget.chooseForSigma k σ hσ)
    k leaf hc (normalize (ExecCNF.formulaSet F)) hw t
    (initial (normalize (ExecCNF.formulaSet F)))
    (initial_descendants _ _) hf
  simpa [ht] using he

end GIR.SAT.Sparsification.Traversal

namespace GIR.SAT.Sparsification.Totality

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open OAI.Algorithms.SubexponentialSAT.SAT
open DisjointBranch SparseCountProgram GIR.SAT.Sparsification.Traversal

variable {n : Nat}

theorem terminalRun_complete_at_width (M k : Nat) (query : CNF (Fin n) → Option Nat)
    (h : ∀ F, WidthAtMost k F → F ≠ ∅ → 0 < n →
      SparsePriority.select F M = none → query F = some (count F)) :
    CompleteAtWidth M k (terminalRun query) := by
  intro F hw hs
  by_cases he : F = ∅
  · subst F
    simp [terminalRun, SqrtLogSpace.count_empty]
  · by_cases hn : n = 0
    · subst n
      simp [terminalRun, he, SqrtLogSpace.count_zero_variables]
    · simp [terminalRun, he, hn, h F hw he (Nat.pos_of_ne_zero hn) hs]

/-- No change to countAutoRun: only the proof of its callback premise is
restricted to the width actually reachable by execution. -/
theorem countAutoRun_complete_at_width (M k : Nat) (hM : 2 ≤ M)
    (query : CNF (Fin n) → Option Nat)
    (h : ∀ F, WidthAtMost k F → F ≠ ∅ → 0 < n →
      SparsePriority.select F M = none → query F = some (count F))
    (F : CNF (Fin n)) (hw : WidthAtMost k F) :
    countAutoRun M query F = some (count F) := by
  unfold countAutoRun
  exact countRun_complete_at_width M k hM (terminalRun query)
    (terminalRun_complete_at_width M k query h) F hw (rootFuel F) le_rfl

#print axioms GIR.SAT.Sparsification.Traversal.stepRun_complete_reachable
#print axioms GIR.SAT.Sparsification.Traversal.runFuel_complete_reachable
#print axioms GIR.SAT.Sparsification.Traversal.countRun_complete_at_width
#print axioms GIR.SAT.Sparsification.Traversal.runFuel_of_finished_reachable
#print axioms GIR.SAT.Sparsification.Traversal.exists_width_callback_finished_visit_bound
#print axioms terminalRun_complete_at_width
#print axioms countAutoRun_complete_at_width

end GIR.SAT.Sparsification.Totality
