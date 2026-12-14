import Mathlib.Computability.TuringMachine.StackTuringMachine

/-! Constructive enumeration of the intermediate control syntax and store.
The enumeration retains occurrences (including repeated subterms) and uses
the supplied label and store lists, rather than selecting an enumeration of
an ambient syntax type. -/
set_option autoImplicit false

namespace GIR.Complexity.TapeControl
open Turing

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
