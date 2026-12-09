import GIR.Complexity.Machine.MeasuredIteration
import GIR.Complexity.Machine.ProducerControlTraversal

/-! Measured lifting of the proved ordered controller walks. The remaining
local obligation is a real Eval witness for each body transition with the
physical frame invariant. The loop bound charges every guard including
the final false guard. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls GIR.Counting

theorem MaskWalk.inductFrom {f : List Bool → β → β} {n a b}
    (h : MaskWalk f n a b) (P : Nat → MaskCursor β → Prop)
    (h0 : P 0 b) (hs : ∀ k c, c.running = true → P k (maskStep f c) → P (k+1) c) : P n a := by
  induction h with
  | nil => exact h0
  | cons hg _ ih => exact hs _ _ hg (ih h0)

theorem ChoiceWalk.inductFrom {f : List Nat → β → β} {n a b}
    (h : ChoiceWalk f n a b) (P : Nat → ChoiceCursor β → Prop)
    (h0 : P 0 b) (hs : ∀ k c, c.running = true → P k (choiceStep f c) → P (k+1) c) : P n a := by
  induction h with
  | nil => exact h0
  | cons hg _ ih => exact hs _ _ hg (ih h0)

/-- Physical mask ports plus a caller-chosen accumulator frame relation.
No arbitrary interpretation of the depth, budget, or path is allowed. -/
def MaskRep {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (c : MaskCursor β) (d : State r s) : Prop :=
  d.regs p.running = c.running ∧ d.regs p.down = c.down ∧
  d.stacks p.remaining = List.replicate c.remaining true ∧
  d.stacks p.budget = List.replicate c.cap true ∧
  d.stacks p.path = c.path ∧ A c.acc d

/-- The actual unary-delimited digit, radix, and remaining-option archives. -/
def ChoiceRep {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (c : ChoiceCursor β) (d : State r s) : Prop :=
  d.regs p.running = c.running ∧ d.regs p.down = c.down ∧
  d.stacks p.remaining = radixWords c.remaining ∧
  d.stacks p.budget = radixWords c.budget ∧
  d.stacks p.path = radixWords c.digits ∧ A c.acc d

theorem mask_loop_eval {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (B n cap : Nat)
    (advance : ∀ c d, c.running = true → MaskRep p A c d →
      ∃ t next, t ≤ B ∧ Eval (maskBody p leaf) t d next ∧ MaskRep p A (maskStep f c) next)
    (z : β) (d : State r s) (initial : MaskRep p A ⟨n,cap,[],true,true,z⟩ d) :
    ∃ t next, t ≤ (2*maskNodeCount n cap)*(B+1)+1 ∧
      Eval (.while p.running (maskBody p leaf)) t d next ∧
      MaskRep p A ⟨n,cap,[],false,false,foldMasks f n cap [] z⟩ next :=
  measuredWalk (maskStep f) MaskCursor.running p.running (maskBody p leaf) B
    (MaskRep p A) (fun _ _ h => h.1) advance _ _ _ d
    (mask_root f n cap z).inductFrom rfl initial

theorem choice_loop_eval {r s : Nat} (p : Ports r s) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (B : Nat) (ds : List Nat)
    (advance : ∀ c d, c.running = true → ChoiceRep p A c d →
      ∃ t next, t ≤ B ∧ Eval (choiceBody p leaf) t d next ∧ ChoiceRep p A (choiceStep f c) next)
    (z : β) (d : State r s) (initial : ChoiceRep p A ⟨ds,[],[],true,true,z⟩ d) :
    ∃ t next, t ≤ (2*choiceNodes ds)*(B+1)+1 ∧
      Eval (.while p.running (choiceBody p leaf)) t d next ∧
      ChoiceRep p A ⟨ds,[],[],false,false,foldChoices f (ds.map List.range) [] z⟩ next :=
  measuredWalk (choiceStep f) ChoiceCursor.running p.running (choiceBody p leaf) B
    (ChoiceRep p A) (fun _ _ h => h.1) advance _ _ _ d
    (choice_root f ds z).inductFrom rfl initial

#print axioms mask_loop_eval
#print axioms choice_loop_eval
end GIR.Complexity.ProducerControl
