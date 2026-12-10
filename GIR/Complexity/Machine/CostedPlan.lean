import GIR.Complexity.Machine.CoarseSimulation
import GIR.Complexity.Machine.MeasuredIteration

/-! A semantic composition boundary above the existing verified macro
simulation. The backend owns concrete state relations and primitive
certificates. Algorithm clients compose typed values and visit bounds.
This is not yet automatic storage allocation or a complete GIR lowering. -/
namespace GIR.Complexity.CostedPlan

open OAI.Algorithms.SubexponentialSAT StructuredCalls
open CoarseSimulation

/-- A representation contract indexed by the common resource dimension.
A consumer must accept the actual state produced by its predecessor. -/
abbrev Boundary (r s : Nat) (α : Type) :=
  Nat → α → State r s → Prop

/-- A fixed executable macro, its semantic result, and a source-level
visit bound. The certificate must hold for every represented input,
not merely an externally chosen initial state. -/
structure Plan {r s : Nat} {α β : Type}
    (C d : Nat) (input : Boundary r s α) (output : Boundary r s β) where
  code : MacroCmd r s
  value : α → β
  visits : α → Nat
  run : ∀ X a st, input X a st →
    ∃ v t e, MacroCmd.Run (localAllowance C d X) code v t st e ∧
      v ≤ visits a ∧ output X (value a) e

/-- Admit an already verified fixed routine at a semantic boundary.
Neither a host function nor a unit-cost arithmetic oracle is executable
merely by being supplied as its semantic result. -/
def ofBlock {r s C d : Nat} {α β : Type}
    {input : Boundary r s α} {output : Boundary r s β}
    (code : Cmd r s) (f : α → β)
    (h : ∀ X a st, input X a st →
      ∃ t e, MacroCmd.Run (localAllowance C d X) (.block code) 1 t st e ∧
        output X (f a) e) : Plan C d input output where
  code := .block code
  value := f
  visits := fun _ => 1
  run := by
    intro X a st ha
    obtain ⟨t,e,hr,ho⟩ := h X a st ha
    exact ⟨1,t,e,hr,Nat.le_refl _,ho⟩

/-- Compose semantically compatible routines once. The intermediate
physical state is supplied by the first routine, not by the caller. -/
def compose {r s C d : Nat} {α β γ : Type}
    {input : Boundary r s α} {middle : Boundary r s β}
    {output : Boundary r s γ}
    (p : Plan C d input middle) (q : Plan C d middle output) :
    Plan C d input output where
  code := .seq p.code q.code
  value := fun a => q.value (p.value a)
  visits := fun a => p.visits a + q.visits (p.value a)
  run := by
    intro X a st ha
    obtain ⟨v,t,m,hp,hv,hm⟩ := p.run X a st ha
    obtain ⟨w,u,e,hq,hw,he⟩ := q.run X (p.value a) m hm
    exact ⟨v+w,t+u,e,.seq hp hq,Nat.add_le_add hv hw,he⟩

/-- Lift the shared measured cursor walk to the existing macro semantics.
The semantic cursor includes any evolving accumulator. The guard must
read the actual machine state, and every visited callback is a fixed
certified plan. The residual budget counts callbacks plus all guard tests,
including the final false guard. No second traversal induction is needed. -/
def whilePlan {r s C d : Nat} {α : Type} {R : Boundary r s α}
    (test : Fin r) (running : α → Bool)
    (body : Plan C d (fun X a st => R X a st ∧ running a = true) R)
    (steps : α → Nat) (finish : α → α) (budget : Nat → α → Nat)
    (guard : ∀ X a st, R X a st → st.regs test = running a)
    (walk : ∀ X a st, R X a st →
      ProducerControl.FiniteCursorWalk body.value running (steps a) a (finish a))
    (stop : ∀ X a st, R X a st → running (finish a) = false)
    (baseBudget : ∀ a, 1 ≤ budget 0 a)
    (advanceBudget : ∀ k a, running a = true →
      body.visits a + budget k (body.value a) + 1 ≤ budget (k+1) a) :
    Plan C d R (fun X a st => R X a st ∧ running a = false) where
  code := .while test body.code
  value := finish
  visits := fun a => budget (steps a) a
  run := by
    intro X a st ha
    let P := localAllowance C d X
    let B := fun v x y => ∃ t, MacroCmd.Run P body.code v t x y
    let L := fun v x y => ∃ t, MacroCmd.Run P (.while test body.code) v t x y
    have advance : ∀ k c e, running c = true → R X c e →
        ∃ v next, v + budget k (body.value c) + 1 ≤ budget (k+1) c ∧
          B v e next ∧ R X (body.value c) next := by
      intro k c e hc he
      obtain ⟨v,t,next,hr,hv,hn⟩ := body.run X c e ⟨he,hc⟩
      exact ⟨v,next,Nat.le_trans
        (Nat.add_le_add_right (Nat.add_le_add_right hv _) _)
        (advanceBudget k c hc),⟨t,hr⟩,hn⟩
    have done : ∀ e, R X (finish a) e → L 1 e e := by
      intro e he
      exact ⟨1,.while_false ((guard X (finish a) e he).trans (stop X a st ha))⟩
    have prepend : ∀ c e u m v next, running c = true → R X c e →
        B u e m → L v m next → L (u+v+1) e next := by
      intro c e u m v next hc he hb hl
      obtain ⟨t,ht⟩ := hb
      obtain ⟨w,hw⟩ := hl
      exact ⟨t+w+1,.while_true ((guard X c e he).trans hc) ht hw⟩
    obtain ⟨v,e,hv,⟨t,ht⟩,he⟩ :=
      ProducerControl.measuredWalkCertificate body.value running budget (R X)
        B L advance (steps a) a (finish a) st (walk X a st ha)
        done prepend (baseBudget (finish a)) ha
    exact ⟨v,t,e,ht,hv,he,stop X a st ha⟩

/-- Relax an input condition at the semantic boundary without changing
the executable. This is not permission to weaken the output contract. -/
def restrict {r s C d : Nat} {α β : Type}
    {input input' : Boundary r s α} {output : Boundary r s β}
    (p : Plan C d input output)
    (h : ∀ X a st, input' X a st → input X a st) :
    Plan C d input' output where
  code := p.code
  value := p.value
  visits := p.visits
  run := fun X a st ha => p.run X a st (h X a st ha)

/-- The existing macro compiler yields the physical run. Clients need
only bound the abstract visit count and the resource dimension. -/
theorem primitive {r s C d : Nat} {α β : Type}
    {input : Boundary r s α} {output : Boundary r s β}
    (p : Plan C d input output) (X : Nat) (a : α) (st : State r s)
    (ha : input X a st) (hX : 1 ≤ X) (i o : Fin s) :
    ∃ e, output X (p.value a) e ∧
      let machine := compiled p.code.lower i o
      Computation.RunsIn (BitProgram.primitive machine).step
        ((BitProgram.primitiveOverhead machine*(C+2))*(X+p.visits a)^(d+1))
        (BitProgram.primitiveCfg machine (st.withPC (some machine.entry)))
        (BitProgram.primitiveCfg machine (e.withPC none)) := by
  obtain ⟨v,t,e,hr,hv,he⟩ := p.run X a st ha
  refine ⟨e,he,?_⟩
  apply Computation.RunsIn.mono (hr.primitive_polynomial hX i o)
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_left hv X) (d+1))

#print axioms ofBlock
#print axioms compose
#print axioms whilePlan
#print axioms restrict
#print axioms primitive
end GIR.Complexity.CostedPlan
