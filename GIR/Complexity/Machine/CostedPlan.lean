import GIR.Complexity.Machine.CoarseSimulation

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
#print axioms restrict
#print axioms primitive
end GIR.Complexity.CostedPlan
