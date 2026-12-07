import GIR.Results.SparsifiedCountTransport
import GIR.Results.ExactLeaf
import GIR.SAT.Sparsification.VisitAccounting

/-! Functional exactness of the existing disjoint DFS with the native
scheduled geographic engine. All leaf premises are discharged by the
proved occurrence and geographic counting theorems. This module does
not assert a finite-machine running-time theorem. -/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Sparsification.Traversal GIR.Sparsification.Totality
open SAT SparseCountProgram

variable {n : Nat}

/-- Exact raw leaf count on width-three input, including the declared
ambient variables not used by the formula. -/
theorem scheduledLeaf_exact (a b g : Nat) (F : RawCNF n)
    (hw : ∀ C ∈ F, C.length ≤ 3)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    scheduledLeaf a b g F = some (rawCount F) :=
  scheduledLeaf_complete_of_graph a b g F hw
    (fun m q hq => GIR.Counting.scheduledRun_exact a b g m q ha hab hg hq)

/-- The actual automatically fueled disjoint traversal counts every
width-three raw CNF exactly. Only arithmetic parameter constraints and
the input width remain; no abstract leaf-correctness premise remains. -/
theorem scheduledSparseRun_exact (M a b g : Nat) (F : RawCNF n)
    (hM : 2 ≤ M) (hw : ∀ C ∈ F, C.length ≤ 3)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    scheduledSparseRun M a b g F = some (rawCount F) :=
  scheduledSparseRun_complete_of_graph M a b g hM F hw
    (fun m q hq => GIR.Counting.scheduledRun_exact a b g m q ha hab hg hq)

/-- The same actual terminal service satisfies the width-restricted
contract used by the sharp disjoint traversal bound. -/
theorem scheduledTerminal_exact_at_width (M a b g : Nat)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    CompleteAtWidth (n := n) M 3 (terminalRun (scheduledSetLeaf a b g)) := by
  apply scheduledSetLeaf_complete_at_width
  intro F hw _ _ _
  exact scheduledLeaf_exact a b g (canonicalRaw F)
    (canonicalRaw_width F 3 hw) ha hab hg

/-- Quantitative certificate for the actual callback-bearing DFS,
without an assumed leaf oracle. The existential fuel bounds the
successful traversal prefix, not the finite-machine bit cost of
computing a transition or the automatic fuel. -/
theorem scheduledSparseRun_finished_visit_bound (F : RawCNF n) (σ : ℚ)
    (hσ : 0 < σ) (hw : ∀ C ∈ F, C.length ≤ 3)
    (a b g : Nat) (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    ∃ t : Nat,
      runFuel (SparseBudget.chooseForSigma 3 σ hσ)
        (terminalRun (scheduledSetLeaf a b g)) t
        (initial (normalize (ExecCNF.formulaSet F))) = some (rawCount F) ∧
      (t : ℝ) ≤
        ((SparseCharging.depthConstant 3 (SparseBudget.chooseForSigma 3 σ hσ) * n + 1 : Nat) : ℝ) ^ 2 *
          (2 : ℝ) ^ ((σ : ℝ) * n) :=
  exists_width_callback_finished_visit_bound F 3 σ (by decide) hσ hw
    (terminalRun (scheduledSetLeaf a b g))
    (scheduledTerminal_exact_at_width (SparseBudget.chooseForSigma 3 σ hσ)
      a b g ha hab hg)

/-- Actual canonical terminal formulas reduce to admitted bounded-degree
instances of the explicit size bound, with the precise unused multiplier. -/
theorem canonical_terminal_contract (F : SAT.CNF (Fin n)) (M : Nat)
    (hM : 2 ≤ M) (hw : SAT.WidthAtMost 3 F)
    (ht : SparsePriority.select F M = none) :
    let r := GIR.Reduction.reduce n (toGIR (canonicalRaw F))
    r.n ≤ 4 * M ^ 2 * n ∧
    GIR.Embedding.validGraph r.n (r.formula.map (List.map Prod.fst)) = true ∧
    rawCount (canonicalRaw F) =
      2 ^ r.unused * GIR.Counting.oracle r.n r.formula := by
  dsimp only
  refine ⟨canonical_terminal_reduction_size F M hM hw ht,
    GIR.Reduction.reduce_validGraph n (toGIR (canonicalRaw F))
      (canonicalRaw_validInput F hw), ?_⟩
  rw [rawCount_eq_listModelCount, listModelCount_eq_oracle]
  exact GIR.Reduction.occurrence_oracle_count_preserving n (toGIR (canonicalRaw F))
    (canonicalRaw_validInput F hw)

/-- Count the actual nonidle controller steps in the automatically
fueled execution. A second successful execution with sharp fuel has the
same unique completed trace length, so coarse rootFuel is not charged as
the number of visits. Per-step machine costs remain separate. -/
theorem scheduledSparseRun_actual_visit_bound (F : RawCNF n) (σ : ℚ)
    (hσ : 0 < σ) (hw : ∀ C ∈ F, C.length ≤ 3)
    (a b g : Nat) (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) :
    let M := SparseBudget.chooseForSigma 3 σ hσ
    let leaf := terminalRun (scheduledSetLeaf (n := n) a b g)
    let s := initial (normalize (ExecCNF.formulaSet F))
    ∃ v : Nat,
      scheduledSparseRun M a b g F = some (rawCount F) ∧
      v ≤ rootFuel (ExecCNF.formulaSet F) ∧
      CompletedVisits M leaf s v (rawCount F) ∧
      (v : ℝ) ≤
        ((SparseCharging.depthConstant 3 M * n + 1 : Nat) : ℝ) ^ 2 *
          (2 : ℝ) ^ ((σ : ℝ) * n) := by
  dsimp only
  let M := SparseBudget.chooseForSigma 3 σ hσ
  let leaf := terminalRun (scheduledSetLeaf (n := n) a b g)
  let s := initial (normalize (ExecCNF.formulaSet F))
  have hM : 2 ≤ M :=
    (SparseBudget.chooseM_spec 3 σ.num.natAbs σ.den
      (SparseBudget.rational_data σ hσ).1).1
  have hExact := scheduledSparseRun_exact M a b g F hM hw ha hab hg
  have hAuto : runFuel M leaf (rootFuel (ExecCNF.formulaSet F)) s =
      some (rawCount F) := hExact
  obtain ⟨v, hv, hTrace⟩ := runFuel_completedVisits M leaf _ s _ hAuto
  obtain ⟨t, hShort, hb⟩ :=
    scheduledSparseRun_finished_visit_bound F σ hσ hw a b g ha hab hg
  have hShort' : runFuel M leaf t s = some (rawCount F) := hShort
  obtain ⟨u, hu, hTrace'⟩ := runFuel_completedVisits M leaf t s _ hShort'
  have he := (CompletedVisits.unique hTrace hTrace').1
  have hle : v ≤ t := he ▸ hu
  have hreal : (v : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  exact ⟨v, hExact, hv, hTrace, hreal.trans hb⟩

#print axioms scheduledSparseRun_actual_visit_bound

#print axioms scheduledLeaf_exact
#print axioms scheduledSparseRun_exact
#print axioms scheduledTerminal_exact_at_width
#print axioms scheduledSparseRun_finished_visit_bound
#print axioms canonical_terminal_contract

end GIR.Sparsification
