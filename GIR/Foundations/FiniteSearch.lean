/- Port of original MIT-licensed research: QueryStreamCodeSearch.lean, revision 446b4bdc36340eea298111b1ce37e304cf19ae95, blob dc10593342ca04a94a70ccd6d7854bda3150f2c5. See docs/milestones/prior-research.md. -/
import GIR.Foundations.FiniteCursor
import Mathlib.Logic.Equiv.Defs

/-! Finite candidate search and predicate-call receipt; the old code-specific
Cayley and ternary graph enumeration are deliberately not imported. -/
namespace GIR.Foundations.FiniteSearch

def firstRun (ok : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | k+1 =>
    match firstRun ok k with
    | some j => some j
    | none => if ok k then some k else none

theorem firstRun_sound (ok : Nat → Bool) (k j : Nat)
    (h : firstRun ok k = some j) : j < k ∧ ok j = true := by
  induction k generalizing j with
  | zero => simp [firstRun] at h
  | succ k ih =>
    cases he : firstRun ok k with
    | none =>
      cases hb : ok k <;> simp [firstRun, he, hb] at h
      subst j
      exact ⟨Nat.lt_succ_self _, hb⟩
    | some i =>
      have hi := ih (j := i) he
      have hj : i = j := by simpa [firstRun, he] using h
      subst j
      exact ⟨Nat.lt.step hi.1, hi.2⟩

theorem firstRun_complete (ok : Nat → Bool) (k : Nat)
    (h : ∃ j < k, ok j = true) : ∃ j, firstRun ok k = some j := by
  induction k with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ k ih =>
    obtain ⟨j,hj,hb⟩ := h
    by_cases hj' : j < k
    · obtain ⟨i,hi⟩ := ih ⟨j,hj',hb⟩
      exact ⟨i, by simp [firstRun, hi]⟩
    · have he : j = k := by omega
      subst j
      cases hh : firstRun ok k with
      | none => exact ⟨k, by simp [firstRun, hh, hb]⟩
      | some i => exact ⟨i, by simp [firstRun, hh]⟩

theorem cursor_eq_firstRun (ok : Nat → Bool) (N : Nat) :
    (GIR.Foundations.FiniteCursor.run ok N).1 = firstRun ok N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [GIR.Foundations.FiniteCursor.run_succ, ih, firstRun]
    rfl

/-- Count predicate calls, including the final explicit candidate check.
    The original decoder, order and acceptance predicate are unchanged. -/
def searchMeteredRun {A : Type*} {N : Nat} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) : Option {a : A // ok a = true} × Nat :=
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  let out := GIR.Foundations.FiniteCursor.run test N
  match out.1 with
  | none => (none,out.2)
  | some j =>
    let a := e ⟨j % N, Nat.mod_lt _ hN⟩
    if ha : ok a = true then (some ⟨a,ha⟩,out.2+1) else (none,out.2+1)

theorem searchMeteredRun_bound {A : Type*} {N : Nat} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) :
    (searchMeteredRun e ok hN).2 ≤ N+1 := by
  have hb := GIR.Foundations.FiniteCursor.run_bound
    (fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)) N
  unfold searchMeteredRun
  dsimp only
  split
  · omega
  · split <;> omega

/-- Return the actual accepted finite candidate, not a chosen witness. -/
def searchRun {A : Type*} {N : Nat} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) : Option {a : A // ok a = true} :=
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  match firstRun test N with
  | none => none
  | some j =>
    let a := e ⟨j % N, Nat.mod_lt _ hN⟩
    if ha : ok a = true then some ⟨a, ha⟩ else none

theorem searchMeteredRun_eq {A : Type*} {N : Nat} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) :
    (searchMeteredRun e ok hN).1 = searchRun e ok hN := by
  unfold searchMeteredRun searchRun
  dsimp only
  rw [cursor_eq_firstRun]
  split <;> try rfl
  split <;> rfl

theorem searchRun_complete {A : Type*} {N : Nat} (e : Fin N ≃ A)
    (ok : A → Bool) (hN : 0 < N) (h : ∃ a, ok a = true) :
    ∃ out, searchRun e ok hN = some out := by
  obtain ⟨a,ha⟩ := h
  let i := e.symm a
  let test := fun j => ok (e ⟨j % N, Nat.mod_lt _ hN⟩)
  have ht : test i.val = true := by
    simpa [test, i, Nat.mod_eq_of_lt i.isLt] using ha
  obtain ⟨j,hj⟩ := firstRun_complete test N ⟨i.val,i.isLt,ht⟩
  have hgood : ok (e ⟨j % N, Nat.mod_lt _ hN⟩) = true :=
    (firstRun_sound test N j hj).2
  refine ⟨⟨e ⟨j % N, Nat.mod_lt _ hN⟩, hgood⟩, ?_⟩
  have hj' : firstRun (fun k => ok (e ⟨k % N, Nat.mod_lt _ hN⟩)) N = some j := hj
  simp only [searchRun, hj', dif_pos hgood]
#print axioms firstRun_sound
#print axioms firstRun_complete
#print axioms cursor_eq_firstRun
#print axioms searchMeteredRun_bound
#print axioms searchMeteredRun_eq
#print axioms searchRun_complete

end GIR.Foundations.FiniteSearch
