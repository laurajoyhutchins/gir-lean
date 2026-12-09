import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.StructuredSpace

/-! Register-generic measured finite calls, independent of DFS semantics.
All prefix bounds refer to actual compiled traces. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open BitProgram StructuredCalls

abbrev Data (R : Nat) := StructuredProgram.State R 1220
abbrev Code (R : Nat) := Cmd R 1220

structure BoundedEval {R : Nat} (command : Code R) (steps : ℕ) (a b : Data R) (bound : ℕ) : Prop where
  eval : Eval command steps a b
  space : ∀ prefixSteps c, prefixSteps ≤ steps →
    Trace (compiled command 256 256) prefixSteps
      (a.withPC (some (compiled command 256 256).entry)) c →
    ∀ i, (c.stacks i).length ≤ bound

namespace BoundedEval
variable {R : Nat} {command first second yes no : Code R} {t u B : ℕ} {a b c : Data R}

theorem final_bound (h : BoundedEval command t a b B) :
    ∀ i, (b.stacks i).length ≤ B :=
  h.space t _ le_rfl (compiled_trace h.eval 256 256)

theorem seq (h : BoundedEval first t a b B) (g : BoundedEval second u b c B) :
    BoundedEval (.seq first second) (t + u) a c B :=
  ⟨h.eval.seq g.eval, StructuredSpace.sequence_stack_bound h.eval g.eval 256 256 h.space g.space
    (compiled (.seq first second) 256 256) (siteAddress (.seq first second))
    (exitAddress (.seq first second)) (compiled_site (.seq first second) 256 256)⟩

theorem ite_true {flag : Fin R} (hf : a.regs flag = true)
    (h : BoundedEval yes t a b B) : BoundedEval (.ite flag yes no) (t + 1) a b B :=
  ⟨.ite_true hf h.eval, StructuredSpace.conditional_true_stack_bound hf h.eval 256 256 h.space
    (compiled (.ite flag yes no) 256 256) (siteAddress (.ite flag yes no))
    (exitAddress (.ite flag yes no)) (compiled_site (.ite flag yes no) 256 256)⟩

theorem ite_false {flag : Fin R} (hf : a.regs flag = false)
    (h : BoundedEval no t a b B) : BoundedEval (.ite flag yes no) (t + 1) a b B :=
  ⟨.ite_false hf h.eval, StructuredSpace.conditional_false_stack_bound hf h.eval 256 256 h.space
    (compiled (.ite flag yes no) 256 256) (siteAddress (.ite flag yes no))
    (exitAddress (.ite flag yes no)) (compiled_site (.ite flag yes no) 256 256)⟩

end BoundedEval

private theorem lifted_call_space {R r s l steps localBound frameBound : ℕ}
    (routine : Program r s l) (register : Fin r ↪ Fin R) (stack : Fin s ↪ Fin 1220)
    (frame : Data R) {a b : State r s}
    (htrace : Trace routine steps (a.withPC (some routine.entry)) (b.withPC none))
    (hlocal : ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace routine prefixSteps (a.withPC (some routine.entry)) c →
      ∀ i, (c.stacks i).length ≤ localBound)
    (hframe : ∀ i, (frame.stacks i).length ≤ frameBound) :
    ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256)
        prefixSteps ((embedState register stack frame a).withPC
          (some (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256).entry)) c →
      ∀ i, (c.stacks i).length ≤ max localBound frameBound := by
  have hsource := StructuredSpace.liftProgram_stack_bound routine register stack
    (frame.withPC none) register.injective stack.injective htrace hlocal hframe
  have he := eval_call_lifted routine register stack frame register.injective stack.injective htrace
  cases he with
  | call p ht =>
      apply StructuredSpace.call_stack_bound (ProgramLinking.liftProgram routine register stack)
        (compiled (.call (ProgramLinking.liftProgram routine register stack)) 256 256)
        (siteAddress (.call (ProgramLinking.liftProgram routine register stack)))
        (exitAddress (.call (ProgramLinking.liftProgram routine register stack)))
        (compiled_site (.call (ProgramLinking.liftProgram routine register stack)) 256 256) ht
      simpa only [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
        StructuredProgram.State.withPC, id_eq] using hsource

/-- Widen a per-stack space certificate without changing the execution. -/
theorem BoundedEval.widen {R t B B' : Nat} {c : Code R} {a b : Data R}
    (h : BoundedEval c t a b B) (hle : B ≤ B') :
    BoundedEval c t a b B' :=
  ⟨h.eval,fun j q hj hq i => (h.space j q hj hq i).trans hle⟩

/-- A genuine routine fits in a wider caller through injective physical ports. -/
theorem bounded_call {R r s l t B : Nat}
    (p : Program r s l) (reg : Fin r ↪ Fin R) (ports : Fin s ↪ Fin 1220)
    (d : Data R) (b : StructuredProgram.State r s)
    (ht : Trace p t ((projectState reg ports d).withPC (some p.entry)) (b.withPC none))
    (hlocal : ∀ j q, j ≤ t →
      Trace p j ((projectState reg ports d).withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ B)
    (hframe : ∀ i, (d.stacks i).length ≤ B) :
    BoundedEval (.call (ProgramLinking.liftProgram p reg ports)) t d
      (embedState reg ports d b) B := by
  have hspace := lifted_call_space p reg ports d ht hlocal hframe
  rw [embedState_project reg ports d reg.injective ports.injective, max_self] at hspace
  exact ⟨eval_call_from_state p reg ports d reg.injective ports.injective ht,hspace⟩

/-- Register-only relocation preserves every stack prefix and charges the
compiled return. No bound depending on the number of registers appears. -/
theorem lift_bounded_registers {R r t B : Nat}
    {c : Code r} (reg : Fin r ↪ Fin R) (d : Data R) (b : Data r)
    (he : BoundedEval c t (projectState reg id d) b B) :
    BoundedEval (liftCommand c 256 256 reg id) (t+1) d (embedState reg id d b) B := by
  have ht := compiled_halt_trace he.eval 256 256
  have hs := StructuredSpace.compiled_halt_stack_bound he.eval 256 256 he.space
  have hframe : ∀ i, (d.stacks i).length ≤ B := by
    intro i
    exact he.space 0 _ (Nat.zero_le _) (.refl _) i
  exact bounded_call (compiled c 256 256) reg (Function.Embedding.refl (Fin 1220))
    d b ht hs hframe

#print axioms BoundedEval.seq
#print axioms BoundedEval.ite_true
#print axioms BoundedEval.ite_false
#print axioms bounded_call
#print axioms lift_bounded_registers
end GIR.Complexity.RegisterDFS
