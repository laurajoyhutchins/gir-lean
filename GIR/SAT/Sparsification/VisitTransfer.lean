import GIR.SAT.Sparsification.ConstructiveDFS

/-! Candidate sharp visit transfer, conditional on the historical callback
completeness predicate. This is not a finite-machine runtime bound. -/
namespace GIR.SAT.Sparsification.Traversal

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open OAI.Algorithms.SubexponentialSAT.SAT
open DisjointBranch SparseCountProgram
variable {n : Nat}

theorem run_step_commute (M t : Nat) (s : State n) :
    run M t (step M s) = step M (run M t s) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih]

theorem run_of_empty (M t : Nat) (s : State n) (h : s.pending = []) :
    run M t s = s := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, ih, step, h]

/-- Replace the coarse potential certificate by the actual finished reference run. -/
theorem runFuel_of_finished (M : Nat) (leaf : CNF (Fin n) → Option Nat)
    (hc : Complete M leaf) (fuel : Nat) (s : State n)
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
      have hr : run M fuel (step M s) = run M (fuel + 1) s := by
        exact run_step_commute M fuel s
      have h' : (run M fuel (step M s)).pending = [] := by
        rw [hr]
        exact h
      simpa [runFuel, hp, stepRun_complete M leaf hc s, hr] using
        ih (step M s) h'

/-- Exact output and the original quantitative visit bound, without using
the coarse exponential potential as the fuel bound. Fuel construction and
all operational costs remain separate obligations. -/
theorem exists_callback_finished_visit_bound (F : RawCNF n) (k : Nat) (σ : ℚ)
    (hk : 2 ≤ k) (hσ : 0 < σ) (hwidth : ∀ C ∈ F, C.length ≤ k)
    (leaf : CNF (Fin n) → Option Nat)
    (hc : Complete (SparseBudget.chooseForSigma k σ hσ) leaf) :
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
  have he := runFuel_of_finished (SparseBudget.chooseForSigma k σ hσ) leaf hc t
      (initial (normalize (ExecCNF.formulaSet F))) hf
  simpa [ht] using he

#print axioms runFuel_of_finished
#print axioms exists_callback_finished_visit_bound

end GIR.SAT.Sparsification.Traversal
