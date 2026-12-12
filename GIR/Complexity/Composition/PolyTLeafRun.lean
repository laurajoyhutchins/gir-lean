import GIR.Complexity.Composition.PolyTOccurrenceRun
import GIR.SAT.OccurrenceMultiplicity

/-! Compose the actual reduced-input preparation with the prepared-data
counter, and restore the exact original-variable multiplicity. The only
computational parameter is the (still outstanding) prepared-data counter.
The reference model enumeration occurs solely in the proof statement. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.SAT.Occurrence
open PolyTOccurrenceRun
abbrev Prep := PolyTPreparationRun.machine
abbrev PreparedOutput := PolyTPreparationRun.Output
abbrev DenseBody := Stepped PreparedOutput Nat
abbrev State (D : DenseBody) := (Input × Prep.σ) ⊕ (Input × D.σ)

set_option maxHeartbeats 500000

def init (D : DenseBody) (x : Input) : State D := .inl (x, Prep.init (preparationInput x))
def advance (D : DenseBody) (s : State D) : State D := s.elim
  (fun p => (Prep.out p.2).elim (.inl (p.1, Prep.step p.2)) (fun b => .inr (p.1,D.init b)))
  (fun p => .inr (p.1,D.step p.2))
def result (D : DenseBody) (s : State D) : Option Nat := s.elim
  (fun _ => none) (fun p => (D.out p.2).map (fun c => finalize (p.1,c)))

abbrev machine (D : DenseBody) : Stepped Input Nat where
  σ := State D
  init := init D
  step := advance D
  out := result D

/-- This is the actual second phase, retaining only the original input
for the final multiplication. The callback cannot bypass a dense run. -/
theorem dense_reaches (D : DenseBody) (x : Input) {s : D.σ} {c T S : Nat}
    (h : D.Reaches S c s T) : (machine D).Reaches (size x+S+1) (finalize (x,c)) (.inr (x,s)) T := by
  induction h with
  | @halt s t ho hs =>
    apply Stepped.Reaches.halt (M:=machine D)
    · change (D.out _).map _ = _; rw [ho]; rfl
    · change size x+size s+1 ≤ _; omega
  | @step s t ho hs _ ih =>
    apply Stepped.Reaches.step (M:=machine D)
    · change (D.out _).map _ = _; rw [ho]; rfl
    · change size x+size s+1 ≤ _; omega
    · exact ih

theorem preparation_reaches (D : DenseBody) (x : Input) {s : Prep.σ} {b : PreparedOutput}
    {c T S U V : Nat} (hp : Prep.Reaches S b s T) (hd : D.Runs b U V c) :
    (machine D).Reaches (size x+max S V+1) (finalize (x,c)) (.inl (x,s)) (T+1+U) := by
  induction hp with
  | @halt s t ho hs =>
    have h : advance D (.inl (x,s)) = .inr (x,D.init b) := by
      change (Prep.out s).elim _ _ = _; rw [ho]; rfl
    have hr := dense_reaches D x hd
    have h' : (machine D).Reaches (size x+max S V+1) (finalize (x,c)) (.inl (x,s)) (U+1) := by
      refine Stepped.Reaches.step (M:=machine D) rfl ?_ ?_
      · change size x+size s+1 ≤ _; have := le_max_left S V; omega
      · rw [show (machine D).step (.inl (x,s)) = .inr (x,D.init b) from h]
        exact hr.mono le_rfl (by have := le_max_right S V; omega)
    exact h'.mono (by omega) le_rfl
  | @step s t ho hs _ ih =>
    have h : advance D (.inl (x,s)) = .inl (x,Prep.step s) := by
      change (Prep.out s).elim _ _ = _; rw [ho]; rfl
    have h' : (machine D).Reaches (size x+max S V+1) (finalize (x,c)) (.inl (x,s)) (t+1+U+1) := by
      refine Stepped.Reaches.step (M:=machine D) rfl ?_ ?_
      · change size x+size s+1 ≤ _; have := le_max_left S V; omega
      · rw [show (machine D).step (.inl (x,s)) = .inl (x,Prep.step s) from h]
        exact ih
    exact h'.mono (by omega) le_rfl

def expected (x : Input) : PreparedOutput := PolyTPreparationRun.expected (preparationInput x)

theorem runs (D : DenseBody) (x : Input) {c T S U V : Nat}
    (hp : Prep.Runs (preparationInput x) T S (expected x))
    (hd : D.Runs (expected x) U V c) :
    (machine D).Runs x (T+1+U) (size x+max S V+1) (finalize (x,c)) :=
  preparation_reaches D x hp hd

theorem finalize_restores_modelCount (x : Input) (hv : validInput x.1.length x.2 = true) :
    finalize (x,(models (reduce x.1.length x.2).n (reduce x.1.length x.2).formula).length) =
      (models x.1.length x.2).length := by
  unfold finalize
  rw [reduced_eq]
  exact (models_length_eq_unusedFactor_mul_reducedLength x.1.length x.2 hv).symm

theorem leaf_returns_modelCount (D : DenseBody) (x : Input) (hv : validInput x.1.length x.2 = true)
    {T S U V : Nat} (hp : Prep.Runs (preparationInput x) T S (expected x))
    (hd : D.Runs (expected x) U V
      (models (reduce x.1.length x.2).n (reduce x.1.length x.2).formula).length) :
    (machine D).Runs x (T+1+U) (size x+max S V+1) (models x.1.length x.2).length := by
  rw [← finalize_restores_modelCount x hv]
  exact runs D x hp hd


#print axioms leaf_returns_modelCount
end GIR.Complexity.PolyTLeafRun
