import GIR.Results.ExactSparsification
import GIR.Complexity.Composition.UniformTerminalDensity

/-! One explicit schedule, selected only from the original ambient dimension.
The executable uses the exact geographic callback and a conservative integer
rounding of the qualified sharp traversal bound, rather than computing the
old literal-mass potential. This is not a finite-machine bit-time theorem.
-/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.SAT.Sparsification.Traversal GIR.SAT.Sparsification.Totality
open OAI.Algorithms.SubexponentialSAT.SAT SparseCountProgram
open GIR.Complexity

variable {n : Nat}

/-- Reciprocal sparsification rate from the shared original-input scale. -/
def uniformRate (n : Nat) : ℚ := 1 / (scheduleScale n : ℚ)

theorem uniformRate_pos (n : Nat) : 0 < uniformRate n := by
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  unfold uniformRate
  positivity

/-- The rational selector and physical threshold use the identical schedule. -/
theorem uniformRate_threshold (n : Nat) :
    SparseBudget.chooseForSigma 3 (uniformRate n) (uniformRate_pos n) =
      scheduleThreshold n := by
  exact SparseBudget.chooseForSigma_reciprocal 3 (scheduleScale n)
    (by have := scheduleScale_ge n; omega) (uniformRate_pos n)

/-- Executable integral upper bound on the number of DFS transitions.
The extra unit in the exponent avoids real arithmetic and rounding in
the executable, including when n=0. -/
def uniformFuel (n : Nat) : Nat :=
  (SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1)^2 *
    2^(n / scheduleScale n + 1)

private theorem uniformRate_mul_le (n : Nat) :
    (uniformRate n : ℝ) * n ≤ ((n / scheduleScale n + 1 : Nat) : ℝ) := by
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have h := (Nat.lt_mul_div_succ n hs).le
  have hr : (n : ℝ) ≤ ((n / scheduleScale n + 1 : Nat) : ℝ) * (scheduleScale n : ℝ) := by
    exact_mod_cast (show n ≤ (n / scheduleScale n + 1) * scheduleScale n by
      simpa [Nat.mul_comm] using h)
  have hsr : (0 : ℝ) < (scheduleScale n : ℝ) := by exact_mod_cast hs
  simp only [uniformRate, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ hsr).mpr hr

theorem uniform_visit_bound_le_fuel (n : Nat) :
    ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
      (2 : ℝ)^((uniformRate n : ℝ)*n) ≤ (uniformFuel n : ℝ) := by
  have hp : (2 : ℝ)^((uniformRate n : ℝ)*n) ≤
      (2 : ℝ)^(n / scheduleScale n + 1 : Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (uniformRate_mul_le n)
  unfold uniformFuel
  push_cast
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Once the real callback-bearing DFS succeeds, additional fuel cannot
change the result or cause more work after the empty-frontier guard. -/
theorem runFuel_extend (M : Nat) (leaf : OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n) → Option Nat)
    (t extra : Nat) (s : State n) (c : Nat)
    (h : runFuel M leaf t s = some c) :
    runFuel M leaf (t+extra) s = some c := by
  induction t generalizing s with
  | zero =>
    cases hp : s.pending with
    | nil => cases extra <;> simpa [runFuel,hp] using h
    | cons node rest => simp [runFuel,hp] at h
  | succ t ih =>
    cases hp : s.pending with
    | nil => simpa [Nat.succ_add,runFuel,hp] using h
    | cons node rest =>
      cases ht : stepRun M leaf s with
      | none => simp [runFuel,hp,ht] at h
      | some u =>
        have hu : runFuel M leaf t u = some c := by
          simpa [runFuel,hp,ht] using h
        simpa [Nat.succ_add,runFuel,hp,ht] using ih u hu

/-- A single computable schedule. Every reduced leaf receives the same
parameters chosen from the original n. No caller-selected accuracy
parameter, proof-only oracle or reference fallback enters this function. -/
def uniformRun (F : RawCNF n) : Option Nat :=
  GIR.SAT.Sparsification.Traversal.countGeographicWithParameters (scheduleThreshold n) (uniformFuel n)
    (terminalRun (countCanonicalSparsificationLeaf 1 (scheduleRate n) (scheduleRate n)))
    (ExecCNF.formulaSet F)

theorem uniformRun_exact (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    uniformRun F = some (rawCount F) := by
  have hg := scheduleRate_ge n
  obtain ⟨t,ht,hb⟩ := countWithSparsification_finished_visit_bound F
    (uniformRate n) (uniformRate_pos n) hw
    1 (scheduleRate n) (scheduleRate n) (by decide) (by omega) (by omega)
  rw [uniformRate_threshold n] at ht hb
  change runFuel (scheduleThreshold n)
    (terminalRun (countCanonicalSparsificationLeaf 1 (scheduleRate n) (scheduleRate n))) t
    (initial (normalize (ExecCNF.formulaSet F))) = some (rawCount F) at ht
  have hb' : (t : ℝ) ≤ (uniformFuel n : ℝ) :=
    hb.trans (uniform_visit_bound_le_fuel n)
  have hf : t ≤ uniformFuel n := by exact_mod_cast hb'
  have he := runFuel_extend (scheduleThreshold n)
    (terminalRun (countCanonicalSparsificationLeaf 1 (scheduleRate n) (scheduleRate n)))
    t (uniformFuel n-t) _ _ ht
  rw [show t + (uniformFuel n-t) = uniformFuel n by omega] at he
  exact he

/-- Total exact counter on the typed width-three input domain.
The success proof is erased; Option.get introduces no default result. -/
def uniformCount (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) : Nat :=
  (uniformRun F).get (by rw [uniformRun_exact F hw]; rfl)

theorem uniformCount_exact (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    uniformCount F hw = rawCount F :=
  Option.some.inj ((Option.some_get _).trans (uniformRun_exact F hw))

/-- Exact decision corollary, without a running-time or ETH assertion. -/
def uniformDecide (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) : Bool :=
  uniformCount F hw != 0

theorem uniformDecide_exact (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    uniformDecide F hw = (rawCount F != 0) := by
  simp [uniformDecide,uniformCount_exact]

#print axioms uniformRate_threshold
#print axioms uniform_visit_bound_le_fuel
#print axioms runFuel_extend
#print axioms uniformRun_exact
#print axioms uniformCount_exact
#print axioms uniformDecide_exact

end GIR.SAT.Sparsification
