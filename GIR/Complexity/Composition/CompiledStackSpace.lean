import GIR.Complexity.Composition.ConstructiveHost
import GIR.Complexity.Representation.FiniteResources

/-! Bounds on the actual numbered Boolean-stack execution. This first
certificate charges worst-case stack growth along a statement tree; it is
conservative and does not yet use the host's phase-boundary invariants. -/
namespace GIR.Complexity.CompiledStackSpace
open Groundwork.TM Turing GIR.Contract.V1

/-- Maximum number of pushes along any path inside a single statement.
Branch alternatives are mutually exclusive. -/
def pushes {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ q => 1+pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

/-- Every stack, including the output stack, is charged. The statement
may contain several pushes even though it is a single TM2 transition. -/
theorem stepAux_stack_bound {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (B : Nat)
    (h : ∀ k, (S k).length ≤ B) :
    ∀ k, ((TM2.stepAux q v S).stk k).length ≤ B+pushes q := by
  induction q generalizing v S B with
  | push p f q ih =>
    have hs : ∀ k, ((Function.update S p (f v :: S p)) k).length ≤ B+1 := by
      intro k
      by_cases he : k = p
      · subst k
        simp only [Function.update_self,List.length_cons]
        exact Nat.succ_le_succ (h p)
      · rw [Function.update_of_ne he]
        exact (h k).trans (Nat.le_succ _)
    intro k
    have hr := ih v (Function.update S p (f v :: S p)) (B+1) hs k
    simpa only [TM2.stepAux,pushes,Nat.add_assoc] using hr
  | peek p f q ih =>
    exact ih (f v (S p).head?) S B h
  | pop p f q ih =>
    have hs : ∀ k, ((Function.update S p (S p).tail) k).length ≤ B := by
      intro k
      by_cases he : k = p
      · subst k
        rw [Function.update_self]
        have hp := h p
        cases he : S p with
        | nil => simp
        | cons a l => simp only [he,List.tail_cons,List.length_cons] at hp ⊢; omega
      · rw [Function.update_of_ne he]
        exact h k
    exact ih (f v (S p).head?) (Function.update S p (S p).tail) B hs
  | load f q ih => exact ih (f v) S B h
  | branch p q r ihq ihr =>
    intro k
    simp only [TM2.stepAux,pushes]
    cases p v
    · exact (ihr v S B h k).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · exact (ihq v S B h k).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => exact fun k => by simpa only [TM2.stepAux,pushes,Nat.add_zero] using h k
  | halt => exact fun k => by simpa only [TM2.stepAux,pushes,Nat.add_zero] using h k

/-- Read a uniform statement allowance from the actual program table. -/
def pushBudget (P : Program) : Nat :=
  FiniteResources.maximum (P.labelMax+1) (fun i => pushes (P.m i))

theorem pushes_le_budget (P : Program) (i : Fin (P.labelMax+1)) :
    pushes (P.m i) ≤ pushBudget P :=
  FiniteResources.le_maximum (fun i => pushes (P.m i)) i

abbrev Configuration (P : Program) := P.Cfg

/-- Actual live Boolean cells across every numbered stack. -/
def stackCells (P : Program) (c : Configuration P) : Nat :=
  FiniteResources.sum (P.stackMax+1) (fun k => (c.stk k).length)

theorem stackCells_le (P : Program) (c : Configuration P) (B : Nat)
    (h : ∀ k, (c.stk k).length ≤ B) :
    stackCells P c ≤ (P.stackMax+1)*B :=
  FiniteResources.sum_le _ h

def StackBound (P : Program) (c : Configuration P) (B : Nat) : Prop :=
  ∀ k, (c.stk k).length ≤ B

theorem one_step_stack_bound (P : Program) {a b : Configuration P} {B : Nat}
    (h : TM2.step P.m a = some b) (ha : StackBound P a B) :
    StackBound P b (B+pushBudget P) := by
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp [TM2.step] at h
  | some i =>
    simp only [TM2.step,Option.some.injEq] at h
    rw [← h]
    intro k
    exact (stepAux_stack_bound (P.m i) v S B ha k).trans
      (Nat.add_le_add_left (pushes_le_budget P i) _)

/-- Every reached configuration of the actual transition function is
bounded, not just the initial and final states. -/
theorem run_stack_bound (P : Program) {a b : Configuration P} {t B : Nat}
    (hr : Run (TM2.step P.m) a t b) (ha : StackBound P a B) :
    StackBound P b (B+t*pushBudget P) := by
  induction t generalizing a b B with
  | zero =>
    change a=b at hr
    subst b
    simpa using ha
  | succ t ih =>
    obtain ⟨c,hc,hr⟩ := hr
    have hb := ih hr (one_step_stack_bound P hc ha)
    have he : (B+pushBudget P)+t*pushBudget P = B+(t+1)*pushBudget P := by
      rw [Nat.add_mul,Nat.one_mul]
      ac_rfl
    exact he ▸ hb

/-- A computable upper bound in Boolean stack cells, including input
and output. This is a space-via-time bound, not an independent workspace
bound. Finite control adds only program-dependent constant space. -/
def totalSpaceBound (P : Program) (L T : Nat) : Nat :=
  (P.stackMax+1)*(L+T*pushBudget P)

theorem prefix_space_bound (P : Program) (x : Word) {c : Configuration P} {t T : Nat}
    (hr : Run (TM2.step P.m) (P.initCfg x) t c) (ht : t ≤ T) :
    stackCells P c ≤ totalSpaceBound P x.length T := by
  have hi : StackBound P (P.initCfg x) x.length := by
    intro k
    change (if k = P.inputStack then x else []).length ≤ x.length
    split <;> simp
  have hb := run_stack_bound P hr hi
  exact stackCells_le P c _ (fun k => (hb k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _))

/-- Report the certified allowances for each compiler phase on a
given typed time and state-size allowance. The stack bound is deliberately
tagged as time-derived. Phase costs are additive, not measurements. -/
structure ComplexityProfile where
  inputLength : Nat
  typedSteps : Nat
  typedWorkspace : Nat
  fixedSteps : Nat
  transitionSteps : Nat
  readoutSteps : Nat
  compiledSteps : Nat
  compiledStackCellsViaTime : Nat

open Groundwork Groundwork.Stepped GIR.Complexity.ConstructiveHost in
def profile {M : Stepped Word Word} (w : Witness M) (L T S : Nat) :
    ComplexityProfile :=
  let r := w.resources
  let n := L+S
  let U := r.programTime T n
  ⟨L,T,S,r.fixed n,T*r.perStep n,4*r.resultLength n+2,U,
    totalSpaceBound (program w) L U⟩

open Groundwork Groundwork.Stepped GIR.Complexity.ConstructiveHost in
theorem profile_sound {M : Stepped Word Word} (w : Witness M)
    (x : Word) (T S : Nat) (b : Word) (h : M.Runs x T S b) :
    let p := profile w x.length T S
    HaltsWithin (program w) x b p.compiledSteps ∧
      ∀ (t : Nat) (c : Configuration (program w)), t ≤ p.compiledSteps →
        Run (TM2.step (program w).m) ((program w).initCfg x) t c →
        stackCells (program w) c ≤
          p.compiledStackCellsViaTime := by
  dsimp only [profile]
  exact ⟨program_within_derived w x T S b h,
    fun _ _ ht hr => prefix_space_bound _ x hr ht⟩

#print axioms profile_sound

#print axioms stepAux_stack_bound
#print axioms prefix_space_bound
end GIR.Complexity.CompiledStackSpace
