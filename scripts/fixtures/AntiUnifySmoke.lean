import AntiUnify
open Lean Meta Elab Term Command Tactic
open LeanVerification.AntiUnify

run_cmd liftTermElabM do
  let xs ← #[← elabTerm (← `(Nat.add_comm 1 2)) none, ← elabTerm (← `(Nat.add_comm 3 4)) none].mapM instantiateMVars
  let p ← propose xs
  unless p.captureCount == 0 && p.arguments.all (·.size == 2) do throwError "closed abstraction"
  let xs ← #[← elabTerm (← `(@id Nat 0)) none, ← elabTerm (← `(@id Bool false)) none].mapM instantiateMVars
  let p ← propose xs
  unless p.captureCount == 0 && p.arguments.all (·.size == 2) do throwError "dependent abstraction"
  let xs ← #[← elabTerm (← `(Nat.add_comm 1 1)) none, ← elabTerm (← `(Nat.add_comm 2 2)) none].mapM instantiateMVars
  let p ← propose xs
  unless p.arguments.all (·.size == 1) do throwError "repeated hole"

elab "test_captures " "[" terms:term,+ "]" n:num : tactic => withMainContext do
  let xs ← terms.getElems.mapM fun stx => do
    let e ← Term.elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let p ← propose xs
  unless p.captureCount == n.getNat do throwError "wrong capture count: {p.captureCount}"

set_option linter.unusedVariables false in
example (a b c d : Nat) (h : a ≤ b) (unused : True) : True := by
  test_captures [Nat.le_trans h (Nat.le_add_right b c), Nat.le_trans h (Nat.le_add_right b d)] 3
  trivial
set_option linter.unusedVariables false in
example (α : Type) (x y : α) : True := by
  test_captures [@Eq.refl α x, @Eq.refl α y] 1
  trivial
set_option linter.unusedVariables false in
example (n : Nat) (x y : Fin n) (h : x = y) : True := by
  test_captures [@Eq.refl (Fin n) x, @Eq.refl (Fin n) y] 1
  trivial
