import GIR.Complexity.Machine.ProducerControlTraversal
import StepMachines.Prog.Stepped

/-! Reuse the existing ordered cursor proofs in the imported stepped
compiler. The orbit list is only a witness in Prop, not an executable
allocation. No physical controller or callback implementation is added. -/
namespace GIR.Complexity.ProducerControl
open Groundwork.Stepped

def cursorStart (running : τ → Bool) (c : τ) : Option τ :=
  if running c then some c else none

/-- Reuse a proved cursor walk as the proof-side orbit of its projected control state.
The accumulator is not part of the live cursor, and no list is allocated at runtime. -/
theorem FiniteCursorWalk.project_orbit_fold {α τ β : Type}
    {step : α → α} {running : α → Bool} {n : Nat} {a b : α}
    (h : FiniteCursorWalk step running n a b) (stop : running b = false)
    (project : α → τ) (live : τ → Bool) (next : τ → τ)
    (observe : α → β) (update : β → τ → β)
    (hguard : ∀ c, live (project c) = running c)
    (hnext : ∀ c, running c = true → project (step c) = next (project c))
    (hvalue : ∀ c, running c = true → observe (step c) = update (observe c) (project c)) :
    ∃ xs : List τ, xs.length = n ∧
      Orbit (fun c => cursorStart live (next c)) (cursorStart live (project a)) xs ∧
      xs.foldl update (observe a) = observe b := by
  induction h with
  | nil c =>
    refine ⟨[], rfl, ?_, rfl⟩
    rw [cursorStart, hguard, stop]
    exact .nil
  | @cons n c d hg ht ih =>
    obtain ⟨xs, hlen, ho, hv⟩ := ih stop
    refine ⟨project c :: xs, by simp [hlen], ?_, ?_⟩
    · have he : cursorStart live (project c) = some (project c) := by
        simp [cursorStart, hguard, hg]
      rw [he]
      apply Orbit.cons
      rw [← hnext c hg]
      exact ho
    · simp only [List.foldl_cons, ← hvalue c hg]
      exact hv

abbrev MaskControl := Nat × Nat × List Bool × Bool × Bool

def maskProject (c : MaskCursor β) : MaskControl :=
  (c.remaining,c.cap,c.path,c.down,c.running)

def maskControlNext (c : MaskControl) : MaskControl :=
  maskProject (maskStep (fun _ _ => ()) ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,()⟩)

def maskControlLive (c : MaskControl) : Bool := c.2.2.2.2

def maskControlUpdate (f : List Bool → β → β) (z : β) (c : MaskControl) : β :=
  if c.2.2.2.1 && (c.1 == 0) then f c.2.2.1.reverse z else z

private theorem mask_project_step (f : List Bool → β → β) (c : MaskCursor β) :
    maskProject (maskStep f c) = maskControlNext (maskProject c) := by
  rcases c with ⟨n,k,p,d,r,z⟩
  cases d <;> cases n <;> cases p with
  | nil => simp [maskStep,maskProject,maskControlNext]
  | cons h t => cases h <;> cases k <;> simp [maskStep,maskProject,maskControlNext]

private theorem mask_observe_step (f : List Bool → β → β) (c : MaskCursor β) :
    (maskStep f c).acc = maskControlUpdate f c.acc (maskProject c) := by
  rcases c with ⟨n,k,p,d,r,z⟩
  cases d <;> cases n <;> cases p with
  | nil => simp [maskStep,maskProject,maskControlUpdate]
  | cons h t => cases h <;> cases k <;> simp [maskStep,maskProject,maskControlUpdate]

theorem mask_walk_orbit (f : List Bool → β → β) {n : Nat} {a b : MaskCursor β}
    (h : FiniteCursorWalk (maskStep f) MaskCursor.running n a b) (stop : b.running = false) :
    ∃ xs : List MaskControl, xs.length = n ∧
      Orbit (fun c => cursorStart maskControlLive (maskControlNext c))
        (cursorStart maskControlLive (maskProject a)) xs ∧
      xs.foldl (maskControlUpdate f) a.acc = b.acc :=
  h.project_orbit_fold stop maskProject maskControlLive maskControlNext MaskCursor.acc
    (maskControlUpdate f) (fun _ => rfl) (fun c _ => mask_project_step f c)
    (fun c _ => mask_observe_step f c)

abbrev ChoiceControl := List Nat × List Nat × List Nat × Bool × Bool

def choiceProject (c : ChoiceCursor β) : ChoiceControl :=
  (c.remaining,c.budget,c.digits,c.down,c.running)

def choiceControlNext (c : ChoiceControl) : ChoiceControl :=
  choiceProject (choiceStep (fun _ _ => ()) ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,()⟩)

def choiceControlLive (c : ChoiceControl) : Bool := c.2.2.2.2

def choiceControlUpdate (f : List Nat → β → β) (z : β) (c : ChoiceControl) : β :=
  if c.2.2.2.1 && c.1.isEmpty then f c.2.2.1.reverse z else z

private theorem choice_project_step (f : List Nat → β → β) (c : ChoiceCursor β) :
    choiceProject (choiceStep f c) = choiceControlNext (choiceProject c) := by
  rcases c with ⟨ds,bs,p,d,r,z⟩
  cases d with
  | false => cases bs with
    | nil => rfl
    | cons b bs => cases p with
      | nil => cases b <;> rfl
      | cons i p => cases b <;> rfl
  | true => cases ds with
    | nil => rfl
    | cons m ds => cases m <;> rfl

private theorem choice_observe_step (f : List Nat → β → β) (c : ChoiceCursor β) :
    (choiceStep f c).acc = choiceControlUpdate f c.acc (choiceProject c) := by
  rcases c with ⟨ds,bs,p,d,r,z⟩
  cases d with
  | false => cases bs with
    | nil => rfl
    | cons b bs => cases p with
      | nil => cases b <;> rfl
      | cons i p => cases b <;> rfl
  | true => cases ds with
    | nil => rfl
    | cons m ds => cases m <;> rfl

theorem choice_walk_orbit (f : List Nat → β → β) {n : Nat} {a b : ChoiceCursor β}
    (h : FiniteCursorWalk (choiceStep f) ChoiceCursor.running n a b) (stop : b.running = false) :
    ∃ xs : List ChoiceControl, xs.length = n ∧
      Orbit (fun c => cursorStart choiceControlLive (choiceControlNext c))
        (cursorStart choiceControlLive (choiceProject a)) xs ∧
      xs.foldl (choiceControlUpdate f) a.acc = b.acc :=
  h.project_orbit_fold stop choiceProject choiceControlLive choiceControlNext ChoiceCursor.acc
    (choiceControlUpdate f) (fun _ => rfl) (fun c _ => choice_project_step f c)
    (fun c _ => choice_observe_step f c)

#print axioms FiniteCursorWalk.project_orbit_fold
#print axioms mask_walk_orbit
#print axioms choice_walk_orbit
end GIR.Complexity.ProducerControl
