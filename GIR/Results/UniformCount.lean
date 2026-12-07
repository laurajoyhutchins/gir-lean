import GIR.Results.ExactSparsification

/-! One explicit schedule, selected only from the original ambient dimension.
The executable uses the exact geographic callback and a conservative integer
rounding of the qualified sharp traversal bound, rather than computing the
old literal-mass potential. This is not a finite-machine bit-time theorem.
-/
namespace GIR.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Sparsification.Traversal GIR.Sparsification.Totality
open SAT SparseCountProgram

variable {n : Nat}

/-- The coupled schedule documented in complexity-coupled-schedule.md. -/
def uniformScale (n : Nat) : Nat := max 3 (Nat.log2 (Nat.log2 (n+2)))

theorem uniformScale_ge (n : Nat) : 3 ≤ uniformScale n := by
  exact le_max_left _ _

def uniformRate (n : Nat) : ℚ := 1 / (uniformScale n : ℚ)

theorem uniformRate_pos (n : Nat) : 0 < uniformRate n := by
  have hs : 0 < uniformScale n := by have := uniformScale_ge n; omega
  unfold uniformRate
  positivity

def uniformThreshold (n : Nat) : Nat :=
  SparseBudget.chooseForSigma 3 (uniformRate n) (uniformRate_pos n)

def uniformGeo (n : Nat) : Nat := (uniformScale n)^5

theorem uniformGeo_gt (n : Nat) : 2 < uniformGeo n := by
  have h := Nat.pow_le_pow_left (uniformScale_ge n) 5
  norm_num at h
  unfold uniformGeo
  omega

/-- Executable integral upper bound on the number of DFS transitions.
The extra unit in the exponent avoids real arithmetic and rounding in
the executable, including when n=0. -/
def uniformFuel (n : Nat) : Nat :=
  (SparseCharging.depthConstant 3 (uniformThreshold n) * n + 1)^2 *
    2^(n / uniformScale n + 1)

private theorem uniformRate_mul_le (n : Nat) :
    (uniformRate n : ℝ) * n ≤ ((n / uniformScale n + 1 : Nat) : ℝ) := by
  have hs : 0 < uniformScale n := by have := uniformScale_ge n; omega
  have h := (Nat.lt_mul_div_succ n hs).le
  have hr : (n : ℝ) ≤ ((n / uniformScale n + 1 : Nat) : ℝ) * (uniformScale n : ℝ) := by
    exact_mod_cast (show n ≤ (n / uniformScale n + 1) * uniformScale n by
      simpa [Nat.mul_comm] using h)
  have hsr : (0 : ℝ) < (uniformScale n : ℝ) := by exact_mod_cast hs
  simp only [uniformRate, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ hsr).mpr hr

theorem uniform_visit_bound_le_fuel (n : Nat) :
    ((SparseCharging.depthConstant 3 (uniformThreshold n) * n + 1 : Nat) : ℝ)^2 *
      (2 : ℝ)^((uniformRate n : ℝ)*n) ≤ (uniformFuel n : ℝ) := by
  have hp : (2 : ℝ)^((uniformRate n : ℝ)*n) ≤
      (2 : ℝ)^(n / uniformScale n + 1 : Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (uniformRate_mul_le n)
  unfold uniformFuel
  push_cast
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Once the real callback-bearing DFS succeeds, additional fuel cannot
change the result or cause more work after the empty-frontier guard. -/
theorem runFuel_extend (M : Nat) (leaf : SAT.CNF (Fin n) → Option Nat)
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
  countRun (uniformThreshold n) (uniformFuel n)
    (terminalRun (scheduledSetLeaf 1 (uniformGeo n) (uniformGeo n)))
    (ExecCNF.formulaSet F)

theorem uniformRun_exact (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    uniformRun F = some (rawCount F) := by
  have hg := uniformGeo_gt n
  obtain ⟨t,ht,hb⟩ := scheduledSparseRun_finished_visit_bound F
    (uniformRate n) (uniformRate_pos n) hw
    1 (uniformGeo n) (uniformGeo n) (by decide) (by omega) (by omega)
  change runFuel (uniformThreshold n)
    (terminalRun (scheduledSetLeaf 1 (uniformGeo n) (uniformGeo n))) t
    (initial (normalize (ExecCNF.formulaSet F))) = some (rawCount F) at ht
  have hb' : (t : ℝ) ≤ (uniformFuel n : ℝ) :=
    hb.trans (uniform_visit_bound_le_fuel n)
  have hf : t ≤ uniformFuel n := by exact_mod_cast hb'
  have he := runFuel_extend (uniformThreshold n)
    (terminalRun (scheduledSetLeaf 1 (uniformGeo n) (uniformGeo n)))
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

#print axioms uniform_visit_bound_le_fuel
#print axioms runFuel_extend
#print axioms uniformRun_exact
#print axioms uniformCount_exact
#print axioms uniformDecide_exact

end GIR.Sparsification
