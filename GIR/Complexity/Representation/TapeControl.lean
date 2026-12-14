import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! Constructive enumeration of the intermediate control syntax and store.
The enumeration retains occurrences (including repeated subterms) and uses
the supplied label and store lists, rather than selecting an enumeration of
an ambient syntax type. -/
set_option autoImplicit false

namespace GIR.Complexity.TapeControl
open Turing

section DecidableControl
variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

/-- Structural equality compares the finite tables of all function-valued
fields; it does not compare functions using classical propositional equality. -/
def stackStmtDecidableEq : DecidableEq (TM2.Stmt Γ Λ σ) := fun a b => by
  induction a generalizing b <;> cases b
  case push.push k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case peek.peek k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case pop.pop k f q ih k' f' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : Decidable (q = q') := ih q'
      exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  case load.load f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch f q r ihq ihr f' q' r' =>
    letI : Decidable (q = q') := ihq q'
    letI : Decidable (r = r') := ihr r'
    exact decidable_of_iff' (f = f' ∧ q = q' ∧ r = r') (by simp)
  case goto.goto f f' =>
    exact decidable_of_iff' (f = f') (by simp)
  case halt.halt => exact isTrue rfl
  all_goals exact isFalse (by intro h; cases h)

/-- Equality of the finite function tables carried by stack actions. -/
def stackActDecidableEq (k : K) : DecidableEq (TM2to1.StAct K Γ σ k) := fun a b => by
  cases a <;> cases b
  case push.push f g => exact decidable_of_iff' (f = g) (by simp)
  case peek.peek f g => exact decidable_of_iff' (f = g) (by simp)
  case pop.pop f g => exact decidable_of_iff' (f = g) (by simp)
  all_goals exact isFalse (by intro h; cases h)

/-- Equality of generated intermediate labels, with dependent stack index
handled before comparing the associated stack action. -/
def stackLabelDecidableEq : DecidableEq (TM2to1.Λ' K Γ Λ σ) := fun a b => by
  letI : DecidableEq (TM2.Stmt Γ Λ σ) := stackStmtDecidableEq
  cases a <;> cases b
  case normal.normal l l' => exact decidable_of_iff' (l = l') (by simp)
  case ret.ret q q' => exact decidable_of_iff' (q = q') (by simp)
  case go.go k s q k' s' q' =>
    by_cases hk : k = k'
    · subst k'
      letI : DecidableEq (TM2to1.StAct K Γ σ k) := stackActDecidableEq k
      exact decidable_of_iff' (s = s' ∧ q = q') (by simp)
    · exact isFalse (fun h => hk (by cases h; rfl))
  all_goals exact isFalse (by intro h; cases h)

end DecidableControl

section DecidableTape
variable {Γ Λ σ : Type} [Fintype Γ] [DecidableEq Γ]
  [Fintype σ] [DecidableEq σ] [DecidableEq Λ]

/-- Compare TM1 instructions structurally and compare their functions
extensionally over the finite symbol and local-store domains. -/
def tapeStmtDecidableEq : DecidableEq (TM1.Stmt Γ Λ σ) := fun a b => by
  induction a generalizing b <;> cases b
  case move.move d q ih d' q' =>
    letI : Decidable (q = q') := ih q'
    letI : DecidableEq Dir := fun x y => by
      cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
    exact decidable_of_iff' (d = d' ∧ q = q') (by simp)
  case write.write f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case load.load f q ih f' q' =>
    letI : Decidable (q = q') := ih q'
    exact decidable_of_iff' (f = f' ∧ q = q') (by simp)
  case branch.branch f q r ihq ihr f' q' r' =>
    letI : Decidable (q = q') := ihq q'
    letI : Decidable (r = r') := ihr r'
    exact decidable_of_iff' (f = f' ∧ q = q' ∧ r = r') (by simp)
  case goto.goto f f' => exact decidable_of_iff' (f = f') (by simp)
  case halt.halt => exact isTrue rfl
  all_goals exact isFalse (by intro h; cases h)

end DecidableTape

section Stack
variable {K Λ σ : Type} {Γ : K → Type}

/-- Stack actions generate two intermediate control labels; other nodes
only contribute their recursively occurring actions. -/
def stackActions : TM2.Stmt Γ Λ σ → List (TM2to1.Λ' K Γ Λ σ)
  | .push k f q => .go k (.push f) q :: .ret q :: stackActions q
  | .peek k f q => .go k (.peek f) q :: .ret q :: stackActions q
  | .pop k f q => .go k (.pop f) q :: .ret q :: stackActions q
  | .load _ q => stackActions q
  | .branch _ q r => stackActions q ++ stackActions r
  | .goto _ | .halt => []

/-- Every normal label and every generated stack-action occurrence. -/
def stackLabels (M : Λ → TM2.Stmt Γ Λ σ) (labels : List Λ) :
    List (TM2to1.Λ' K Γ Λ σ) :=
  labels.flatMap fun l => .normal l :: stackActions (M l)

/-- Membership agrees with the library's support construction.
This bridge is proof-only; the enumeration itself needs no equality
or choice on the intermediate syntax. -/
theorem mem_stackActions (q : TM2.Stmt Γ Λ σ) (l : TM2to1.Λ' K Γ Λ σ) :
    l ∈ stackActions q ↔ l ∈ TM2to1.trStmts₁ q := by
  induction q <;> simp [stackActions, TM2to1.trStmts₁, *, or_assoc]

theorem mem_stackLabels (M : Λ → TM2.Stmt Γ Λ σ) (labels : List Λ)
    (S : Finset Λ) (hS : ∀ l, l ∈ labels ↔ l ∈ S)
    (l : TM2to1.Λ' K Γ Λ σ) :
    l ∈ stackLabels M labels ↔ l ∈ TM2to1.trSupp M S := by
  simp [stackLabels, TM2to1.trSupp, List.mem_flatMap, Finset.mem_biUnion,
    hS, mem_stackActions]

end Stack

section Tape
variable {Γ Λ σ : Type}

/-- Preorder traversal of the statement occurrences of the intermediate
single-tape program. No deduplication or equality of functions is needed. -/
def substatements : TM1.Stmt Γ Λ σ → List (TM1.Stmt Γ Λ σ)
  | Q@(.move _ q) => Q :: substatements q
  | Q@(.write _ q) => Q :: substatements q
  | Q@(.load _ q) => Q :: substatements q
  | Q@(.branch _ q r) => Q :: (substatements q ++ substatements r)
  | Q => [Q]

theorem mem_substatements (q r : TM1.Stmt Γ Λ σ) :
    r ∈ substatements q ↔ r ∈ TM1.stmts₁ q := by
  induction q <;> simp [substatements, TM1.stmts₁, *, or_assoc]

variable [Inhabited Λ] [Inhabited σ]

/-- Explicit control-state enumeration: syntax occurrences paired with
local store values, plus the halted control at each store value. -/
def states (M : Λ → TM1.Stmt Γ Λ σ) (labels : List Λ) (stores : List σ) :
    List (TM1to0.Λ' M) :=
  (none :: (labels.flatMap fun l => substatements (M l)).map some).flatMap
    fun q => stores.map fun v => (q,v)

theorem mem_states [Fintype σ] (M : Λ → TM1.Stmt Γ Λ σ)
    (labels : List Λ) (stores : List σ) (S : Finset Λ)
    (hS : ∀ l, l ∈ labels ↔ l ∈ S) (hv : ∀ v, v ∈ stores)
    (q : TM1to0.Λ' M) :
    q ∈ states M labels stores ↔ q ∈ TM1to0.trStmts M S := by
  rcases q with ⟨q,v⟩
  cases q <;>
    simp [states, TM1to0.trStmts, TM1.stmts, List.mem_flatMap,
      Finset.mem_biUnion, hS, hv, mem_substatements, Option.mem_def]

end Tape
end GIR.Complexity.TapeControl
