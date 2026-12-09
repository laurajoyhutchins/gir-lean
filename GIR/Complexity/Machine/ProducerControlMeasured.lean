import GIR.Complexity.Machine.ProducerControlTraversal

/-! Measured lifting of the proved ordered controller walks. The remaining
local obligation is a real Eval witness for each body transition with the
physical frame invariant. The loop bound charges every guard including
the final false guard. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls GIR.Counting

/-- One finite execution principle. The walk certifies traversal and termination;
the callback establishes the next representation and pays for the body and guard
from a remaining budget. The budget may depend on the remaining cursor, not
just on the number of iterations. -/
theorem measuredWalkBudget {α : Type} {r s : Nat}
    (step : α → α) (running : α → Bool)
    (test : Fin r) (body : Cmd r s) (budget : Nat → α → Nat)
    (R : α → State r s → Prop)
    (guard : ∀ c d, R c d → d.regs test = running c)
    (advance : ∀ k c d, running c = true → R c d →
      ∃ t next, t + budget k (step c) + 1 ≤ budget (k+1) c ∧
        Eval body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : ∀ (P : Nat → α → Prop),
      P 0 b → (∀ k c, running c = true → P k (step c) → P (k+1) c) → P n a)
    (stop : running b = false) (baseBudget : 1 ≤ budget 0 b)
    (initial : R a d) :
    ∃ t next, t ≤ budget n a ∧ Eval (.while test body) t d next ∧ R b next := by
  apply walk (fun k c => ∀ d, R c d → ∃ t next,
      t ≤ budget k c ∧ Eval (.while test body) t d next ∧ R b next) _ _ d initial
  · intro e he
    exact ⟨1,e,baseBudget,.while_false ((guard b e he).trans stop),he⟩
  · intro k c hc ih e he
    obtain ⟨u,m,hu,hm,hr⟩ := advance k c e hc he
    obtain ⟨v,next,hv,hn,hfinal⟩ := ih m hr
    exact ⟨u+v+1,next,by omega,.while_true ((guard c e he).trans hc) hm hn,hfinal⟩

/-- Constant body cost is the existing special case of the budget theorem. -/
theorem measuredWalk {α : Type} {r s : Nat}
    (step : α → α) (running : α → Bool)
    (test : Fin r) (body : Cmd r s) (bound : Nat)
    (R : α → State r s → Prop)
    (guard : ∀ c d, R c d → d.regs test = running c)
    (advance : ∀ c d, running c = true → R c d →
      ∃ t next, t ≤ bound ∧ Eval body t d next ∧ R (step c) next)
    (n : Nat) (a b : α) (d : State r s)
    (walk : ∀ (P : Nat → α → Prop),
      P 0 b → (∀ k c, running c = true → P k (step c) → P (k+1) c) → P n a)
    (stop : running b = false) (initial : R a d) :
    ∃ t next, t ≤ n*(bound+1)+1 ∧ Eval (.while test body) t d next ∧ R b next := by
  apply measuredWalkBudget step running test body (fun k _ => k*(bound+1)+1)
    R guard _ n a b d walk stop (by simp) initial
  intro k c e hc he
  obtain ⟨u,m,hu,hm,hr⟩ := advance c e hc he
  refine ⟨u,m,?_,hm,hr⟩
  rw [Nat.succ_mul]
  omega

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

#print axioms measuredWalkBudget
#print axioms measuredWalk
#print axioms mask_loop_eval
#print axioms choice_loop_eval
end GIR.Complexity.ProducerControl
