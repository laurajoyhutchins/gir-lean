/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Authors of the CSLib relation infrastructure: Bolton Bailey.
Released under Apache 2.0; see LICENSE-APACHE and vendor/atlas/LICENSE.

Adapted 2026-12-14 for GIR: retain only the bounded-reachability, stack
growth and timed TM2-to-TM0 simulation closure; combine in an isolated
namespace, replace upstream package imports with direct Mathlib imports.
No machine semantics or theorem bounds are changed.

ATLAS revision a9785304e36b6a5c2f3d0154ee833526fe834b6e
  CSLibExt/Computability/Machines/Turing/SingleTape/TM2Time.lean (e70c7f29ffa7a0fda5e581f4420e93a4fa6bd2bf)
  MathlibExt/Computability/TuringMachine/Translation/TM2ToTM0.lean (e6cd9ebf56867ea38ede376113df901878d4ee27)
  MathlibExt/Computability/TuringMachine/Composition.lean (6d830ac90ebbf7049c9cadc81daa5760f2b01bd0)
CSLib revision 22b39634cb3dc80d829683ad1f65c5680b722309
  Cslib/Foundations/Relation/RelatesInSteps.lean (921b4e9229a740df512f79f11ff8b0e9b9740380)
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic

set_option autoImplicit false

namespace GIR.TapeSimulation

section CountedRelation

variable {α : Type*} {r : α → α → Prop} {a b c : α} {n m : ℕ}

namespace Relation

/--
A relation `r` relates two elements of `α` in `n` steps
if there is a chain of `n` pairs `(t_i, t_{i+1})` such that `r t_i t_{i+1}` for each `i`,
starting from the first element and ending at the second.
-/
inductive RelatesInSteps (r : α → α → Prop) : α → α → ℕ → Prop
  | refl (a : α) : RelatesInSteps r a a 0
  | tail (t t' t'' : α) (n : ℕ) (h₁ : RelatesInSteps r t t' n) (h₂ : r t' t'') :
      RelatesInSteps r t t'' (n + 1)

theorem RelatesInSteps.reflTransGen (h : RelatesInSteps r a b n) : ReflTransGen r a b := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ h ih => exact .tail ih h

/-- If `b` is reachable from `a` via `r`, then they relate to each other for some number
of steps. -/
theorem ReflTransGen.relatesInSteps (h : ReflTransGen r a b) : ∃ n, RelatesInSteps r a b n := by
  induction h with
  | refl => exact ⟨0, .refl a⟩
  | tail _ _ ih =>
    obtain ⟨n, _⟩ := ih
    exact ⟨n + 1, by grind [RelatesInSteps]⟩

lemma RelatesInSteps.single {a b : α} (h : r a b) : RelatesInSteps r a b 1 :=
  tail a a b 0 (refl a) h

theorem RelatesInSteps.head (t t' t'' : α) (n : ℕ) (h₁ : r t t')
    (h₂ : RelatesInSteps r t' t'' n) : RelatesInSteps r t t'' (n+1) := by
  induction h₂ with
  | refl =>
    exact single h₁
  | tail _ _ n _ hcd hac =>
    exact tail _ _ _ (n + 1) hac hcd

@[elab_as_elim]
theorem RelatesInSteps.head_induction_on {motive : ∀ (a : α) (n : ℕ), RelatesInSteps r a b n → Prop}
    {a : α} {n : ℕ} (h : RelatesInSteps r a b n) (hrefl : motive b 0 (.refl b))
    (hhead : ∀ {a c n} (h' : r a c) (h : RelatesInSteps r c b n),
      motive c n h → motive a (n + 1) (h.head a c b n h')) :
    motive a n h := by
  induction h with
  | refl => exact hrefl
  | tail t' b' m hstep hrt'b' hstep_ih =>
    apply hstep_ih
    · exact hhead hrt'b' _ hrefl
    · exact fun h1 h2 ↦ hhead h1 (.tail _ t' b' _ h2 hrt'b')

lemma RelatesInSteps.zero {a b : α} (h : RelatesInSteps r a b 0) : a = b := by
  cases h
  rfl

@[simp]
lemma RelatesInSteps.zero_iff {a b : α} : RelatesInSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesInSteps.zero
  · intro rfl
    exact RelatesInSteps.refl a

lemma RelatesInSteps.trans {a b c : α} {n m : ℕ}
    (h₁ : RelatesInSteps r a b n) (h₂ : RelatesInSteps r b c m) :
    RelatesInSteps r a c (n + m) := by
  induction h₂ generalizing a n with
  | refl => simp [h₁]
  | tail t' t'' k hsteps hstep ih =>
    rw [← Nat.add_assoc]
    exact .tail _ t' t'' (n + k) (ih h₁) hstep

lemma RelatesInSteps.succ {n : ℕ} (h : RelatesInSteps r a b (n + 1)) :
    ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  cases h with
  | tail t' _ _ hsteps hstep => exact ⟨t', hsteps, hstep⟩

lemma RelatesInSteps.succ_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  constructor
  · exact RelatesInSteps.succ
  · rintro ⟨t', h_steps, h_red⟩
    exact .tail _ t' b n h_steps h_red

lemma RelatesInSteps.succ' {a b : α} {n : ℕ} (h : RelatesInSteps r a b (n + 1)) :
    ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  obtain ⟨t', hsteps, hstep⟩ := succ h
  cases n with
  | zero =>
    rw [zero_iff] at hsteps
    subst hsteps
    exact ⟨b, hstep, .refl _⟩
  | succ k' =>
    obtain ⟨t''', h_red''', h_steps'''⟩ := succ' hsteps
    exact ⟨t''', h_red''', .tail _ _ b k' h_steps''' hstep⟩

lemma RelatesInSteps.succ'_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  constructor
  · exact succ'
  · rintro ⟨t', h_red, h_steps⟩
    exact h_steps.head a t' b n h_red

/-! ## RelatesWithinSteps - only requires an upper bound on the number of steps -/

/--
`RelatesWithinSteps` is a variant of `RelatesInSteps` that allows for a loose bound.
It states that `a` relates to `b` in *at most* `n` steps.
-/
def RelatesWithinSteps (r : α → α → Prop) (a b : α) (n : ℕ) : Prop :=
  ∃ m ≤ n, RelatesInSteps r a b m

/-- `RelatesInSteps` implies `RelatesWithinSteps` with the same bound. -/
lemma RelatesWithinSteps.of_relatesInSteps {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    RelatesWithinSteps r a b n :=
  ⟨n, Nat.le_refl n, h⟩

lemma RelatesWithinSteps.refl (a : α) : RelatesWithinSteps r a a 0 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.refl a)

lemma RelatesWithinSteps.single {a b : α} (h : r a b) : RelatesWithinSteps r a b 1 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.single h)

lemma RelatesWithinSteps.zero {a b : α} (h : RelatesWithinSteps r a b 0) : a = b := by
  obtain ⟨_, hm, hevals⟩ := h
  simp_all

@[simp]
lemma RelatesWithinSteps.zero_iff {a b : α} : RelatesWithinSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesWithinSteps.zero
  · rintro rfl
    exact RelatesWithinSteps.refl a

/-- Transitivity of `RelatesWithinSteps` in the sum of the step bounds. -/
@[trans]
lemma RelatesWithinSteps.trans {a b c : α} {n₁ n₂ : ℕ}
    (h₁ : RelatesWithinSteps r a b n₁) (h₂ : RelatesWithinSteps r b c n₂) :
    RelatesWithinSteps r a c (n₁ + n₂) := by
  obtain ⟨m₁, hm₁, hevals₁⟩ := h₁
  obtain ⟨m₂, hm₂, hevals₂⟩ := h₂
  exact ⟨m₁ + m₂, by lia, hevals₁.trans hevals₂⟩


end Relation


end CountedRelation

namespace MetaMathlibExt.TM2ToTM0

open Turing

section Translation

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} [Inhabited Λ] [Inhabited σ]
  (M : Λ → TM2.Stmt Γ Λ σ)

/-- **Two-step single-tape translation of a multi-stack machine.** For a multi-stack Turing
machine $M$ with stacks indexed by $K$ and stack alphabets $\Gamma_k$, this is the single-tape
machine obtained by translating $M$ first into a single-tape machine with a store and then into a
plain single-tape machine. Its tape alphabet consists of a bottom-of-stack flag together with one
optional symbol of $\Gamma_k$ for each stack $k$. Its states are pairs of an optional statement of
the intermediate machine and a value of the internal state of $M$. -/
abbrev tr : TM0.Machine (TM2to1.Γ' K Γ) (TM1to0.Λ' (TM2to1.tr M)) :=
  TM1to0.tr (TM2to1.tr M)

/-- **The emulation halts iff the multi-stack machine halts.** Let $M$ be a multi-stack Turing
machine with stacks indexed by $K$, let $k \in K$, and let $L$ be a list over the alphabet of stack
$k$. The single-tape emulation of $M$, started on the tape encoding of the stacks with $L$ on stack
$k$ and all other stacks empty, halts if and only if $M$, started with $L$ on stack $k$ and all
other stacks empty, halts. -/
theorem tr_eval_dom (k : K) (L : List (Γ k)) :
    (TM0.eval (tr M) (TM2to1.trInit k L)).Dom ↔ (TM2.eval M k L).Dom := by
  rw [TM1to0.tr_eval]
  exact TM2to1.tr_eval_dom M k L

/-- **The emulation visits finitely many states.** Let $M$ be a multi-stack Turing machine whose
internal state type is finite, and let $S$ be a finite set of labels that supports $M$. Then the
single-tape emulation of $M$ is supported by an explicit finite set of states built from $S$ through
the two translations: this set contains the initial state and is closed under the transitions of the
emulation. -/
theorem tr_supports [Fintype σ] {S : Finset Λ} (ss : TM2.Supports M S) :
    TM0.Supports (tr M) ↑(TM1to0.trStmts (TM2to1.tr M) (TM2to1.trSupp M S)) :=
  TM1to0.tr_supports _ (TM2to1.tr_supports M ss)

omit [DecidableEq K] [Inhabited Λ] [Inhabited σ] in
/-- **Every statement is supported by all labels.** If the label type $\Lambda$ is finite, then
every statement of a multi-stack Turing machine with labels $\Lambda$ is supported by the finite set
of all labels: every label it can jump to lies in this set. -/
theorem supportsStmt_univ [Fintype Λ] : ∀ q : TM2.Stmt Γ Λ σ, TM2.SupportsStmt Finset.univ q
  | .push _ _ q => supportsStmt_univ q
  | .peek _ _ q => supportsStmt_univ q
  | .pop _ _ q => supportsStmt_univ q
  | .load _ q => supportsStmt_univ q
  | .branch _ q₁ q₂ => ⟨supportsStmt_univ q₁, supportsStmt_univ q₂⟩
  | .goto _ => fun _ ↦ Finset.mem_univ _
  | .halt => trivial

omit [DecidableEq K] [Inhabited σ] in
/-- **A multi-stack machine is supported by all its labels.** A multi-stack Turing machine with
finitely many labels is supported by the set of all its labels: this set contains the default label,
and every statement of the machine is supported by it. -/
theorem supports_univ [Fintype Λ] : TM2.Supports M Finset.univ :=
  ⟨Finset.mem_univ _, fun q _ ↦ supportsStmt_univ (M q)⟩

end Translation

/-! ### Bundled machines -/

/-- The main label of a bundled machine, as its default label (scoped). -/
scoped instance inhabitedMainLabel (tm : FinTM2) : Inhabited tm.Λ := ⟨tm.main⟩

/-- **The initial configuration of a bundled multi-stack machine.** For a bundled multi-stack Turing
machine and every list $l$ over the alphabet of its input stack, the initial configuration of the
bundled machine on $l$ equals the generic multi-stack initial configuration with $l$ on the input
stack, when the main label is taken as the default label. -/
theorem initList_eq_init (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    initList tm l = TM2.init tm.k₀ l := by
  simp only [initList, TM2.init]
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h
    simp
  · simp [h]

end MetaMathlibExt.TM2ToTM0


namespace MetaMathlibExt.TM2Composition
open Turing Function
open scoped BigOperators
attribute [local instance] FinTM2.ΛFin

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- **Number of push instructions in a TM2 statement.** For a statement $q$ of a multi-stack
Turing machine (Mathlib's TM2 model), this is the number of push nodes in $q$: a push node counts
$1$ plus the count of its continuation; peek, pop and load nodes count as their continuation; a
branch counts the sum of its two branches; goto and halt count $0$.

It is an upper bound on the number of symbols pushed in one step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- **Push bound of a finite multi-stack Turing machine.** For a finite multi-stack Turing
machine $M$ (Mathlib's TM2 model with finitely many labels), the push bound of $M$ is the sum,
over all labels $l$ of $M$, of the number of push instructions in the statement that $M$
assigns to $l$.

No stack of $M$ grows by more than the push bound in a single step. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply'] at h
      change Option.bind ((flip bind M.step)^[n] (some c)) M.step = some d at h
      obtain ⟨c', hrun, hstep⟩ := Option.bind_eq_some_iff.mp h
      have h₁ := ih c c' hrun
      have h₂ := length_step M k hstep
      rw [Nat.mul_succ]
      omega

/-- **Stacks of the initial configuration are no longer than the input.** Let $M$ be a finite
multi-stack Turing machine (Mathlib's TM2 model with finitely many stacks, function labels and
internal states, and a finite input alphabet) with input stack $k_0$, and let $l$ be a list of
symbols from the alphabet of stack $k_0$. Then for every stack $k$ of $M$, the stack $k$ in the
initial configuration of $M$ on input $l$ has length at most the length of $l$.

The initial configuration holds $l$ on stack $k_0$ and leaves every other stack empty. -/
theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]



end MetaMathlibExt.TM2Composition

open Function _root_.Turing _root_.Turing.TM2to1 GIR.TapeSimulation.Relation
open scoped BigOperators

namespace Cslib.Turing.TM2Time

/-! ### Multi-stack steps on the `TM1` emulator -/

section TM2ToTM1

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} (M : Λ → TM2.Stmt Γ Λ σ)

/-- **The emulator walks right to the top of a stack.** Let $M$ be a multi-stack machine, $k$ a
stack, $L$ tape contents whose $k$-th track lists a stack $S$ from bottom to top, and
$n \le |S|$. In the $\mathrm{TM1}$ emulator of $M$, the configuration in the state that walks to
stack $k$ (for a given stack action and continuation), with internal state $v$ and head at the
bottom marker of $L$, reaches in exactly $n$ steps the same configuration with the head moved
$n$ cells to the right. -/
theorem relatesInSteps_go {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) (v : σ)
    {S : List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k) = ListBlank.mk (S.map some).reverse) (n : ℕ) (H : n ≤ S.length) :
    RelatesInSteps (fun a b ↦ b ∈ TM1.step (tr M) a)
      ⟨some (.go k o q), v, Tape.mk' ∅ (addBottom L)⟩
      ⟨some (.go k o q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ n := by
  induction n with
  | zero => exact .refl _
  | succ n IH =>
    refine .tail _ _ _ _ (IH (le_of_lt H)) ?_
    rw [iterate_succ_apply']
    simp only [TM1.step, TM1.stepAux, tr, Tape.mk'_nth_nat, Tape.move_right_n_head,
      addBottom_nth_snd, Option.mem_def]
    rw [stk_nth_val _ hL, List.getElem?_eq_getElem]
    · rfl
    · rwa [List.length_reverse]

/-- **The emulator walks back to the bottom.** Let $M$ be a multi-stack machine and $L$ tape
contents. For every $n$, in the $\mathrm{TM1}$ emulator of $M$, the configuration in the return
state (for a given continuation), with internal state $v$ and head $n$ cells to the right of the
bottom marker of $L$, reaches in exactly $n$ steps the same configuration with the head at the
bottom marker. -/
theorem relatesInSteps_ret {q : TM2.Stmt Γ Λ σ} {v : σ} {L : ListBlank (∀ k, Option (Γ k))}
    (n : ℕ) :
    RelatesInSteps (fun a b ↦ b ∈ TM1.step (tr M) a)
      ⟨some (.ret q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩
      ⟨some (.ret q), v, Tape.mk' ∅ (addBottom L)⟩ n := by
  induction n with
  | zero => exact .refl _
  | succ n IH =>
    refine .head _ _ _ _ ?_ IH
    simp only [Option.mem_def, TM1.step]
    rw [Option.some_inj, tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat,
      addBottom_nth_succ_fst, TM1.stepAux, iterate_succ', comp_apply, Tape.move_right_left]
    rfl

omit [DecidableEq K] in
/-- A stack action grows its stack by at most one symbol. -/
private theorem length_stWrite_le {k : K} (v : σ) (l : List (Γ k)) (s : StAct K Γ σ k) :
    (stWrite v l s).length ≤ l.length + 1 := by
  cases s <;> simp [stWrite]
  omega

omit [DecidableEq K] in
/-- A stack action is one node of the statement tree. -/
private theorem sizeOf_stRun {k : K} (s : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ) :
    sizeOf q + 1 ≤ sizeOf (stRun s q) := by
  cases s <;> simp only [stRun, TM2.Stmt.push.sizeOf_spec, TM2.Stmt.peek.sizeOf_spec,
    TM2.Stmt.pop.sizeOf_spec] <;> omega

/-- The step bound of a statement is monotone in its size. -/
private theorem stepBound_mono {a b : ℕ} (H : ℕ) (h : a ≤ b) :
    a * (2 * (H + a) + 2) ≤ b * (2 * (H + b) + 2) :=
  Nat.mul_le_mul h (by omega)

/-- **Running one statement on the emulator.** Let $M$ be a multi-stack machine and $N$ a
statement over the same stack alphabets, labels and internal states, and write $|N|$ for the
structural size of $N$. Let $H \in \mathbb{N}$, let $v$ be an internal state, let $S$ be a
family of stacks $S_k$, each of height at most $H$, and let $L$ be tape contents whose $k$-th
track lists $S_k$ from bottom to top, for every $k$. Running the translation of $N$ in the
$\mathrm{TM1}$ emulator of $M$ from state $v$, with the head at the bottom marker of $L$, gives
a configuration that reaches, in some number $m \le |N| (2 (H + |N|) + 2)$ of emulator steps,
a configuration representing the result of running $N$ from state $v$ on the stacks $S$: it
has the corresponding label and the same internal state, and its head is at the bottom marker
of a tape whose $k$-th track lists the $k$-th resulting stack from bottom to top. -/
theorem exists_relatesInSteps_stepAux (N : TM2.Stmt Γ Λ σ) :
    ∀ (H : ℕ) (v : σ) (S : ∀ k, List (Γ k)) (L : ListBlank (∀ k, Option (Γ k))),
      (∀ k, L.map (proj k) = ListBlank.mk ((S k).map some).reverse) →
      (∀ k, (S k).length ≤ H) →
      ∃ b m, TrCfg (TM2.stepAux N v S) b ∧
        RelatesInSteps (fun a b ↦ b ∈ TM1.step (tr M) a)
          (TM1.stepAux (trNormal N) v (Tape.mk' ∅ (addBottom L))) b m ∧
        m ≤ sizeOf N * (2 * (H + sizeOf N) + 2) := by
  induction N using stmtStRec with
  | run k s q IH =>
    intro H v S L hL hS
    rw [trNormal_run, step_run]
    obtain ⟨L', hL', hrun⟩ :=
      tr_respects_aux₂ (Λ := Λ) (q := TM1.Stmt.goto fun _ _ ↦ Λ'.ret q) hL s
    have hS' : ∀ k', (update S k (stWrite v (S k) s) k').length ≤ H + 1 := by
      intro k'
      rcases eq_or_ne k' k with rfl | hk
      · rw [update_self]
        exact (length_stWrite_le v _ s).trans (by have := hS k'; omega)
      · rw [update_of_ne hk]
        exact (hS k').trans (Nat.le_succ H)
    obtain ⟨b, m, hb, hr, hm⟩ := IH (H + 1) _ _ L' hL' hS'
    refine ⟨b, (S k).length + 1 + (update S k (stWrite v (S k) s) k).length + 1 + m, hb, ?_, ?_⟩
    · have hgo := relatesInSteps_go M s q v (hL k) _ le_rfl
      have hstep : (⟨some (.ret q), stVar v (S k) s, (Tape.move Dir.right)^[
          (update S k (stWrite v (S k) s) k).length] (Tape.mk' ∅ (addBottom L'))⟩ :
            TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) ∈
          TM1.step (tr M) ⟨some (.go k s q), v,
            (Tape.move Dir.right)^[(S k).length] (Tape.mk' ∅ (addBottom L))⟩ := by
        simp only [Option.mem_def, TM1.step]
        rw [Option.some_inj, tr, TM1.stepAux, Tape.move_right_n_head, Tape.mk'_nth_nat,
          addBottom_nth_snd, stk_nth_val _ (hL k),
          List.getElem?_eq_none (le_of_eq List.length_reverse), Option.isNone, cond, hrun,
          TM1.stepAux]
      have hret := relatesInSteps_ret M (q := q) (v := stVar v (S k) s) (L := L')
        (update S k (stWrite v (S k) s) k).length
      have hlast : TM1.stepAux (trNormal q) (stVar v (S k) s) (Tape.mk' ∅ (addBottom L')) ∈
          TM1.step (tr M) ⟨some (.ret q), stVar v (S k) s, Tape.mk' ∅ (addBottom L')⟩ := by
        simp only [Option.mem_def, TM1.step]
        rw [Option.some_inj, tr, TM1.stepAux, Tape.mk'_head, addBottom_head_fst]
        rfl
      exact (((hgo.tail _ _ _ _ hstep).trans hret).tail _ _ _ _ hlast).trans hr
    · have hsz := sizeOf_stRun s q
      have hk := hS k
      have hk' := hS' k
      have e : (sizeOf q + 1) * (2 * (H + (sizeOf q + 1)) + 2) =
          sizeOf q * (2 * (H + 1 + sizeOf q) + 2) + (2 * H + 2 * sizeOf q + 4) := by ring
      have := stepBound_mono H hsz
      omega
  | load a q IH =>
    intro H v S L hL hS
    obtain ⟨b, m, hb, hr, hm⟩ := IH H (a v) S L hL hS
    exact ⟨b, m, hb, hr, hm.trans (stepBound_mono H (by
      rw [TM2.Stmt.load.sizeOf_spec]; omega))⟩
  | branch p q₁ q₂ IH₁ IH₂ =>
    intro H v S L hL hS
    have h₁ : sizeOf q₁ ≤ sizeOf (TM2.Stmt.branch p q₁ q₂) := by
      rw [TM2.Stmt.branch.sizeOf_spec]; omega
    have h₂ : sizeOf q₂ ≤ sizeOf (TM2.Stmt.branch p q₁ q₂) := by
      rw [TM2.Stmt.branch.sizeOf_spec]; omega
    cases hp : p v
    · obtain ⟨b, m, hb, hr, hm⟩ := IH₂ H v S L hL hS
      refine ⟨b, m, ?_, ?_, hm.trans (stepBound_mono H h₂)⟩
      · simpa only [TM2.stepAux, hp, Bool.cond_false] using hb
      · simpa only [trNormal, TM1.stepAux, hp, Bool.cond_false] using hr
    · obtain ⟨b, m, hb, hr, hm⟩ := IH₁ H v S L hL hS
      refine ⟨b, m, ?_, ?_, hm.trans (stepBound_mono H h₁)⟩
      · simpa only [TM2.stepAux, hp, Bool.cond_true] using hb
      · simpa only [trNormal, TM1.stepAux, hp, Bool.cond_true] using hr
  | goto l =>
    intro H v S L hL hS
    exact ⟨_, 0, ⟨_, hL⟩, .refl _, Nat.zero_le _⟩
  | halt =>
    intro H v S L hL hS
    exact ⟨_, 0, ⟨_, hL⟩, .refl _, Nat.zero_le _⟩

/-- **One multi-stack step costs at most $1 + B(2(H + B) + 2)$ emulator steps.** Let $M$ be a
multi-stack machine in which the statement of every label has size at most $B$, and consider its
emulation by a single-tape machine with an internal store that keeps the stacks side by side on
its tape. Let $c$ be a configuration of $M$ in which every stack has height at most $H$, and let
$c_1$ be a configuration of the emulator that represents $c$. If $M$ moves from $c$ to $c'$ in one
step, then there is a configuration $c_1'$ of the emulator that represents $c'$ and that the
emulator reaches from $c_1$ in at most $1 + B(2(H + B) + 2)$ steps.

The size of a statement is its structural size as a term. This is a counted form of the
correctness of the emulation. -/
theorem exists_relatesWithinSteps_tm1_of_step {B H : ℕ} (hB : ∀ l, sizeOf (M l) ≤ B)
    {c c' : TM2.Cfg Γ Λ σ} {c₁ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ} (hc : TrCfg c c₁)
    (hH : ∀ k, (c.stk k).length ≤ H) (h : TM2.step M c = some c') :
    ∃ c₁', TrCfg c' c₁' ∧
      RelatesWithinSteps (fun a b ↦ b ∈ TM1.step (tr M) a) c₁ c₁'
        (1 + B * (2 * (H + B) + 2)) := by
  obtain @⟨- | l, v, S, L, hL⟩ := hc
  · cases h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    obtain ⟨b, m, hb, hr, hm⟩ := exists_relatesInSteps_stepAux M (M l) H v S L hL hH
    exact ⟨b, hb, m + 1, by have := stepBound_mono H (hB l); omega, .head _ _ _ _ rfl hr⟩

/-- **The emulation halts where the multi-stack machine halts**: a halted configuration is
related only to configurations of the single-tape emulation that do not step. -/
theorem tm0_step_eq_none_of_step_eq_none [Inhabited Λ] [Inhabited σ] {c : TM2.Cfg Γ Λ σ}
    {c₁ : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ} (hc : TrCfg c c₁) (h : TM2.step M c = none) :
    TM0.step (MetaMathlibExt.TM2ToTM0.tr M) (TM1to0.trCfg (tr M) c₁) = none := by
  obtain @⟨- | l, v, S, L, hL⟩ := hc
  · rfl
  · cases h

end TM2ToTM1

/-! ### `TM1` steps on `TM0` -/

section TM1ToTM0

variable {Γ Λ σ : Type*}

/-- The largest number of `move` and `write` nodes on a path through a `TM1` statement: the
`TM0` steps that `TM1to0.tr` spends on a run of the statement, besides the final `goto` or
`halt`. -/
private def moves : TM1.Stmt Γ Λ σ → ℕ
  | .move _ q => moves q + 1
  | .write _ q => moves q + 1
  | .load _ q => moves q
  | .branch _ q₁ q₂ => max (moves q₁) (moves q₂)
  | .goto _ => 0
  | .halt => 0

/-- Two configurations with the same successor reach the same configurations in a positive
number of steps. -/
private theorem relatesInSteps_of_step_eq {α : Type*} {f : α → Option α} {a a' b : α} {n : ℕ}
    (h : f a' = f a) (hr : RelatesInSteps (fun x y ↦ y ∈ f x) a b (n + 1)) :
    RelatesInSteps (fun x y ↦ y ∈ f x) a' b (n + 1) := by
  obtain ⟨t, ht, hr⟩ := hr.succ'
  exact .head _ _ _ _ (h ▸ ht) hr

variable [Inhabited Γ] [Inhabited Λ] [Inhabited σ] (M : Λ → TM1.Stmt Γ Λ σ)

/-- `TM1to0.tr` runs a statement in one `TM0` step per `move` and `write` on its path, plus one
for the final `goto` or `halt`: a counted form of `TM1to0.tr_respects`. -/
private theorem exists_relatesInSteps_trAux (q : TM1.Stmt Γ Λ σ) :
    ∀ (v : σ) (T : Tape Γ), ∃ n, n ≤ moves q ∧
      RelatesInSteps (fun a b ↦ b ∈ TM0.step (TM1to0.tr M) a) ⟨(some q, v), T⟩
        (TM1to0.trCfg M (TM1.stepAux q v T)) (n + 1) := by
  induction q with
  | move d q IH =>
    intro v T
    obtain ⟨n, hn, hr⟩ := IH v (T.move d)
    exact ⟨n + 1, by simp only [moves]; omega, .head _ _ _ _ rfl hr⟩
  | write a q IH =>
    intro v T
    obtain ⟨n, hn, hr⟩ := IH v (T.write (a T.1 v))
    exact ⟨n + 1, by simp only [moves]; omega, .head _ _ _ _ rfl hr⟩
  | load a q IH =>
    intro v T
    obtain ⟨n, hn, hr⟩ := IH (a T.1 v) T
    exact ⟨n, hn, relatesInSteps_of_step_eq (by rfl) hr⟩
  | branch p q₁ q₂ IH₁ IH₂ =>
    intro v T
    cases hp : p T.1 v
    · obtain ⟨n, hn, hr⟩ := IH₂ v T
      refine ⟨n, by simp only [moves]; omega, ?_⟩
      rw [show TM1.stepAux (.branch p q₁ q₂) v T = TM1.stepAux q₂ v T by
        simp only [TM1.stepAux, hp, Bool.cond_false]]
      exact relatesInSteps_of_step_eq
        (by simp only [TM0.step, TM1to0.tr, TM1to0.trAux, hp]; rfl) hr
    · obtain ⟨n, hn, hr⟩ := IH₁ v T
      refine ⟨n, by simp only [moves]; omega, ?_⟩
      rw [show TM1.stepAux (.branch p q₁ q₂) v T = TM1.stepAux q₁ v T by
        simp only [TM1.stepAux, hp, Bool.cond_true]]
      exact relatesInSteps_of_step_eq
        (by simp only [TM0.step, TM1to0.tr, TM1to0.trAux, hp]; rfl) hr
  | goto l =>
    intro v T
    exact ⟨0, le_rfl,
      .single (congr_arg some (congr (congr_arg TM0.Cfg.mk rfl) (Tape.write_self T)))⟩
  | halt =>
    intro v T
    exact ⟨0, le_rfl,
      .single (congr_arg some (congr (congr_arg TM0.Cfg.mk rfl) (Tape.write_self T)))⟩

/-- `m` steps of a `TM1` machine whose statements have at most `B` moves and writes on each path
take at most `(B + 1) m` steps of `TM1to0.tr`. -/
private theorem relatesWithinSteps_trCfg {B : ℕ} (hM : ∀ l, moves (M l) ≤ B)
    {c c' : TM1.Cfg Γ Λ σ} {m : ℕ} (h : RelatesInSteps (fun a b ↦ b ∈ TM1.step M a) c c' m) :
    RelatesWithinSteps (fun a b ↦ b ∈ TM0.step (TM1to0.tr M) a) (TM1to0.trCfg M c)
      (TM1to0.trCfg M c') ((B + 1) * m) := by
  induction h with
  | refl => exact .refl _
  | tail t' t'' m _ hstep ih =>
    rw [Nat.mul_succ]
    refine ih.trans ?_
    obtain ⟨_ | l, v, T⟩ := t'
    · cases hstep
    · simp only [TM1.step, Option.mem_def, Option.some.injEq] at hstep
      subst hstep
      obtain ⟨n, hn, hr⟩ := exists_relatesInSteps_trAux M (M l) v T
      exact ⟨n + 1, by have := hM l; omega, hr⟩

end TM1ToTM0

section Emulator

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} (M : Λ → TM2.Stmt Γ Λ σ)

omit [DecidableEq K] in
/-- The translation of a multi-stack statement only moves to other labels: it never moves or
writes. -/
private theorem moves_trNormal (N : TM2.Stmt Γ Λ σ) :
    moves (trNormal N : TM1.Stmt (Γ' K Γ) (Λ' K Γ Λ σ) σ) = 0 := by
  induction N <;> simp_all [trNormal, moves]

/-- Every statement of the `TM1` emulator has at most two moves and writes on each path. -/
private theorem moves_tr (l : Λ' K Γ Λ σ) : moves (tr M l) ≤ 2 := by
  cases l with
  | normal l => simp [tr, moves_trNormal]
  | go k s q => cases s <;> simp [tr, trStAct, moves]
  | ret q => simp [tr, moves, moves_trNormal]

/-- **Each step of the $\mathrm{TM1}$ emulator is at most three single-tape steps.** Let $M$ be
a multi-stack machine with a default label and a default internal state. If the
$\mathrm{TM1}$ emulator of $M$ goes from $c$ to $c'$ in exactly $m$ steps, then the
single-tape emulation of $M$ goes from the single-tape form of $c$ to the single-tape form of
$c'$ in at most $3m$ steps. -/
theorem relatesWithinSteps_tm0_of_relatesInSteps_tm1 [Inhabited Λ] [Inhabited σ]
    {c c' : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ} {m : ℕ}
    (h : RelatesInSteps (fun a b ↦ b ∈ TM1.step (tr M) a) c c' m) :
    RelatesWithinSteps (fun a b ↦ b ∈ TM0.step (MetaMathlibExt.TM2ToTM0.tr M) a)
      (TM1to0.trCfg (tr M) c) (TM1to0.trCfg (tr M) c') (3 * m) :=
  relatesWithinSteps_trCfg (tr M) (moves_tr M) h

end Emulator

/-! ### Runs of bundled machines -/

section Bundled

open scoped MetaMathlibExt.TM2ToTM0

attribute [local instance] FinTM2.ΛFin

/-- **Emulation constant.** For a bundled multi-stack machine $M$, the emulation constant is
$C = 3(2B + 1) + P$, where $B = \sum_l |M(l)|$ is the total structural size of the statements
$M(l)$ over all labels $l$ (so each statement has size at most $B$), and $P$ is the push bound
of $M$, the total number of push instructions in its statements, which bounds the number of
pushes in one step. -/
noncomputable def emulationConstant (tm : FinTM2) : ℕ :=
  3 * (2 * ∑ l, sizeOf (tm.m l) + 1) + MetaMathlibExt.TM2Composition.pushBound tm

/-- The arithmetic of one more step of the run. -/
private theorem bound_succ {X P B C t n k : ℕ} (hC : 3 * (2 * B + 1) + P ≤ C)
    (hn : n ≤ C * t * (X + C * t + 1)) (hk : k ≤ 3 * (1 + B * (2 * (X + P * t + B) + 2))) :
    n + k ≤ C * (t + 1) * (X + C * (t + 1) + 1) := by
  have h₁ : 3 * (1 + B * (2 * (X + P * t + B) + 2)) ≤
      3 * (2 * B + 1) * (X + P * t + B + 1) := by
    ring_nf; omega
  have h₂ : P * t ≤ C * t := Nat.mul_le_mul_right t (by omega)
  have h₃ : 3 * (2 * B + 1) * (X + P * t + B + 1) ≤ C * (X + C * (t + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by rw [Nat.mul_succ]; omega)
  have h₄ : C * t * (X + C * t + 1) ≤ C * t * (X + C * (t + 1) + 1) :=
    Nat.mul_le_mul_left _ (by rw [Nat.mul_succ]; omega)
  have e : C * (t + 1) * (X + C * (t + 1) + 1) =
      C * t * (X + C * (t + 1) + 1) + C * (X + C * (t + 1) + 1) := by ring
  omega

/-- **Quadratic overhead of the single-tape emulation.** Let $M$ be a bundled multi-stack
machine with emulation constant $C$, and $L$ an input for its input stack. If $M$, started on
$L$, reaches a configuration $c$ after $t$ steps, then the single-tape emulation of $M$,
started on the encoding of $L$, reaches in some number $n \le C t (|L| + C t + 1)$ of steps the
single-tape form of a configuration of the $\mathrm{TM1}$ emulator of $M$ that represents $c$:
it has the corresponding label and the same internal state, and its head is at the bottom
marker of a tape whose $k$-th track lists the $k$-th stack of $c$ from bottom to top. -/
theorem exists_tm0_run_of_tm2_run (tm : FinTM2) (L : List (tm.Γ tm.k₀)) {c : tm.Cfg} {t : ℕ}
    (h : (flip bind tm.step)^[t] (some (initList tm L)) = some c) :
    ∃ (c₁ : TM1.Cfg (Γ' tm.K tm.Γ) (Λ' tm.K tm.Γ tm.Λ tm.σ) tm.σ) (n : ℕ),
      TrCfg c c₁ ∧
      RelatesInSteps (fun a b ↦ b ∈ TM0.step (MetaMathlibExt.TM2ToTM0.tr tm.m) a)
        (TM0.init (trInit tm.k₀ L)) (TM1to0.trCfg (tr tm.m) c₁) n ∧
      n ≤ emulationConstant tm * t * (L.length + emulationConstant tm * t + 1) := by
  induction t generalizing c with
  | zero =>
    simp only [iterate_zero, id, Option.some.injEq] at h
    subst h
    refine ⟨TM1.init (trInit tm.k₀ L), 0, ?_, .refl _, by simp⟩
    rw [MetaMathlibExt.TM2ToTM0.initList_eq_init]
    exact trCfg_init tm.k₀ L
  | succ t IH =>
    rw [iterate_succ_apply'] at h
    obtain ⟨c', hc', hstep⟩ : ∃ c', (flip bind tm.step)^[t] (some (initList tm L)) = some c' ∧
        tm.step c' = some c := by
      cases e : (flip bind tm.step)^[t] (some (initList tm L)) with
      | none => rw [e] at h; cases h
      | some c' => rw [e] at h; exact ⟨c', rfl, h⟩
    obtain ⟨c₁, n, hc₁, hr, hn⟩ := IH hc'
    have hH : ∀ k, (c'.stk k).length ≤
        L.length + MetaMathlibExt.TM2Composition.pushBound tm * t := fun k ↦
      (MetaMathlibExt.TM2Composition.length_iter tm k t _ _ hc').trans
        (Nat.add_le_add_right (MetaMathlibExt.TM2Composition.initList_stk_length_le tm L k) _)
    obtain ⟨c₁', hc₁', m, hm, hr₁⟩ := exists_relatesWithinSteps_tm1_of_step tm.m
      (fun l ↦ Finset.single_le_sum (f := fun l ↦ sizeOf (tm.m l)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)) hc₁ hH hstep
    obtain ⟨k, hk, hr₀⟩ := relatesWithinSteps_tm0_of_relatesInSteps_tm1 tm.m hr₁
    exact ⟨c₁', n + k, hc₁', hr.trans hr₀, bound_succ le_rfl hn (hk.trans (by omega))⟩

/-- **Single-tape emulation of halting multi-stack runs.** Let $M$ be a bundled multi-stack
machine with emulation constant $C$, and $L$ an input for its input stack. If $M$, started on
$L$, reaches after $t$ steps a configuration $c$ from which it does not step, then the
single-tape emulation of $M$, started on the encoding of $L$, reaches in some number
$n \le C t (|L| + C t + 1)$ of steps a configuration from which it does not step. That
configuration is the single-tape form of a configuration of the $\mathrm{TM1}$ emulator of $M$
that represents $c$: it has the corresponding label and the same internal state, and its head
is at the bottom marker of a tape whose $k$-th track lists the $k$-th stack of $c$ from bottom
to top. -/
theorem exists_tm0_halt_of_tm2_halt (tm : FinTM2) (L : List (tm.Γ tm.k₀)) {c : tm.Cfg} {t : ℕ}
    (h : (flip bind tm.step)^[t] (some (initList tm L)) = some c) (hc : tm.step c = none) :
    ∃ (c₁ : TM1.Cfg (Γ' tm.K tm.Γ) (Λ' tm.K tm.Γ tm.Λ tm.σ) tm.σ) (n : ℕ),
      TrCfg c c₁ ∧
      RelatesInSteps (fun a b ↦ b ∈ TM0.step (MetaMathlibExt.TM2ToTM0.tr tm.m) a)
        (TM0.init (trInit tm.k₀ L)) (TM1to0.trCfg (tr tm.m) c₁) n ∧
      TM0.step (MetaMathlibExt.TM2ToTM0.tr tm.m) (TM1to0.trCfg (tr tm.m) c₁) = none ∧
      n ≤ emulationConstant tm * t * (L.length + emulationConstant tm * t + 1) := by
  obtain ⟨c₁, n, hc₁, hr, hn⟩ := exists_tm0_run_of_tm2_run tm L h
  exact ⟨c₁, n, hc₁, hr, tm0_step_eq_none_of_step_eq_none tm.m hc₁ hc, hn⟩

end Bundled

end Cslib.Turing.TM2Time


end GIR.TapeSimulation
