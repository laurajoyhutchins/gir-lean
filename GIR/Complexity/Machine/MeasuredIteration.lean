import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! The shared finite iteration proof does not depend on any GIR traversal,
polynomial representation, or particular producer ports. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls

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


/-- Common specialization for an ordered, non-short-circuiting list scan.
The list is a mathematical cursor, not an executable allocation. -/
theorem measuredList {α : Type} {r s : Nat}
    (test : Fin r) (body : Cmd r s) (budget : List α → Nat)
    (R : List α → State r s → Prop)
    (guard : ∀ xs d, R xs d → d.regs test = !xs.isEmpty)
    (advance : ∀ x xs d, R (x::xs) d →
      ∃ t next, t + budget xs + 1 ≤ budget (x::xs) ∧
        Eval body t d next ∧ R xs next)
    (baseBudget : 1 ≤ budget []) (xs : List α) (d : State r s)
    (initial : R xs d) :
    ∃ t next, t ≤ budget xs ∧ Eval (.while test body) t d next ∧ R [] next := by
  have walk : ∀ (ys : List α) (P : Nat → List α → Prop),
      P 0 [] →
      (∀ k ys, !ys.isEmpty = true → P k ys.tail → P (k+1) ys) →
      P ys.length ys := by
    intro ys P h0 hs
    induction ys with
    | nil => exact h0
    | cons y ys ih => exact hs ys.length (y::ys) rfl ih
  refine measuredWalkBudget List.tail (fun ys => !ys.isEmpty) test body
    (fun _ ys => budget ys) R guard ?_ xs.length xs [] d (walk xs) rfl baseBudget initial
  intro k ys e hrun hR
  cases ys with
  | nil => simp at hrun
  | cons y ys => exact advance y ys e hR

/-- Every prefix of a compiled terminating run has a concrete stack-bit
bound. This is a conservative bound (total elapsed instruction allowance);
it counts the actual intermediate stack states, not only endpoints. -/
theorem eval_halt_prefix_space {r s : Nat} {cmd : Cmd r s} {n T : Nat}
    {a b : State r s} (h : Eval cmd n a b) (ht : n ≤ T)
    (input output : Fin s) :
    let p := compiled cmd input output
    BitProgram.Trace p (n+1) (a.withPC (some p.entry)) (b.withPC none) ∧
      ∀ k c, k ≤ n+1 → BitProgram.Trace p k (a.withPC (some p.entry)) c →
        BitProgram.dataBits c ≤ BitProgram.stackBits a.stacks + T+1 := by
  dsimp only
  refine ⟨compiled_halt_trace h input output,?_⟩
  intro k c hk htrace
  have hs := BitProgram.trace_dataBits (compiled cmd input output) htrace
  change BitProgram.dataBits c ≤ BitProgram.stackBits a.stacks + k at hs
  omega

#print axioms measuredWalkBudget
#print axioms measuredWalk
#print axioms measuredList
#print axioms eval_halt_prefix_space
end GIR.Complexity.ProducerControl
