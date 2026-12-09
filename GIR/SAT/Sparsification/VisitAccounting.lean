import GIR.SAT.Sparsification.ReachableWidth

namespace GIR.SAT.Sparsification.Traversal

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open SparseCountProgram

variable {n : Nat}

/-- A completed run records only nonidle controller steps, with the same
stepRun and early stopping test as runFuel. This is a proof relation, not
an alternative executable counting algorithm. -/
inductive CompletedVisits (M : Nat) (leaf : CNF (Fin n) → Option Nat) :
    State n → Nat → Nat → Prop where
  | done (s : State n) (hp : s.pending = []) : CompletedVisits M leaf s 0 s.total
  | next {s u : State n} {t c : Nat} (hne : s.pending ≠ [])
      (hs : stepRun M leaf s = some u) (ht : CompletedVisits M leaf u t c) :
      CompletedVisits M leaf s (t + 1) c

theorem runFuel_completedVisits (M : Nat) (leaf : CNF (Fin n) → Option Nat)
    (fuel : Nat) (s : State n) (c : Nat)
    (hr : runFuel M leaf fuel s = some c) :
    ∃ t : Nat, t ≤ fuel ∧ CompletedVisits M leaf s t c := by
  induction fuel generalizing s with
  | zero =>
    cases hp : s.pending with
    | nil =>
      have hc : s.total = c := by simpa [runFuel, hp] using hr
      subst c
      exact ⟨0, Nat.le_refl _, .done s hp⟩
    | cons node rest => simp [runFuel, hp] at hr
  | succ fuel ih =>
    cases hp : s.pending with
    | nil =>
      have hc : s.total = c := by simpa [runFuel, hp] using hr
      subst c
      exact ⟨0, Nat.zero_le _, .done s hp⟩
    | cons node rest =>
      cases hs : stepRun M leaf s with
      | none => simp [runFuel, hp, hs] at hr
      | some u =>
        have hu : runFuel M leaf fuel u = some c := by
          simpa [runFuel, hp, hs] using hr
        obtain ⟨t, ht, hv⟩ := ih u hu
        exact ⟨t+1, Nat.succ_le_succ ht, .next (by simp [hp]) hs hv⟩

theorem CompletedVisits.unique {M : Nat} {leaf : CNF (Fin n) → Option Nat}
    {s : State n} {i j c d : Nat}
    (hi : CompletedVisits M leaf s i c) (hj : CompletedVisits M leaf s j d) :
    i = j ∧ c = d := by
  induction hi generalizing j d with
  | done s hp =>
    cases hj <;> simp_all
  | @next s u i c hne hs ht ih =>
    cases hj with
    | done => simp_all
    | @next _ v j d hne' hs' ht' =>
      have huv : u = v := Option.some.inj (hs.symm.trans hs')
      subst v
      obtain ⟨he, hc⟩ := ih ht'
      exact ⟨congrArg (· + 1) he, hc⟩

#print axioms runFuel_completedVisits
#print axioms CompletedVisits.unique
end GIR.SAT.Sparsification.Traversal
