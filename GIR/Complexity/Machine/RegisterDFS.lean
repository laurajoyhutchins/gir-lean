import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSNative
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Register-parametric physical DFS. Keep the pinned 80-register controller
and its verified routines unchanged; invoke their compiled tables at fixed
injective register ports. The leaf itself is native to the full register
capacity. Every additional subroutine return is charged. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data (R : Nat) := StructuredProgram.State R 1220
abbrev Code (R : Nat) := Cmd R 1220

def regs {R : Nat} (h : 80 ≤ R) : Fin 80 ↪ Fin R := Fin.castLEEmb h

def project {R : Nat} (h : 80 ≤ R) (d : Data R) : SparseDFSProgram.Data :=
  projectState (regs h) id d

noncomputable def install {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : SparseDFSProgram.Data) : Data R :=
  embedState (regs h) id d a

@[simp] theorem project_stacks {R : Nat} (h : 80 ≤ R) (d : Data R) :
    (project h d).stacks = d.stacks := rfl

@[simp] theorem project_reg {R : Nat} (h : 80 ≤ R) (d : Data R) (i : Fin 80) :
    (project h d).regs i = d.regs (regs h i) := rfl

@[simp] theorem install_stack {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : SparseDFSProgram.Data) (i : Fin 1220) :
    (install h d a).stacks i = a.stacks i :=
  embedState_stack (regs h) id d a Function.injective_id i

@[simp] theorem install_reg {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : SparseDFSProgram.Data) (i : Fin 80) :
    (install h d a).regs (regs h i) = a.regs i :=
  embedState_register (regs h) id d a (regs h).injective i

@[simp] theorem project_install {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : SparseDFSProgram.Data) : project h (install h d a) = a :=
  projectState_embed (regs h) id d a (regs h).injective Function.injective_id

@[simp] theorem install_project {R : Nat} (h : 80 ≤ R) (d : Data R) :
    install h d (project h d) = d :=
  embedState_project (regs h) id d (regs h).injective Function.injective_id

theorem install_register_frame {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : SparseDFSProgram.Data) (i : Fin R) (hi : 80 ≤ i.val) :
    (install h d a).regs i = d.regs i := by
  apply embedState_register_frame
  rintro ⟨j,rfl⟩
  exact (Nat.not_le_of_lt j.isLt) hi

/-- Compile and invoke an actual existing controller fragment. No data is
projected or installed by an executable instruction; these are assertions
about the relocated program. The final return contributes one step. -/
def lift {R : Nat} (h : 80 ≤ R) (c : SparseDFSProgram.Code) : Code R :=
  liftCommand c 256 256 (regs h) id

structure BoundedEval {R : Nat} (command : Code R) (steps : Nat)
    (a b : Data R) (bound : Nat) : Prop where
  eval : Eval command steps a b
  space : ∀ prefixSteps c, prefixSteps ≤ steps →
    Trace (compiled command 256 256) prefixSteps
      (a.withPC (some (compiled command 256 256).entry)) c →
    ∀ i, (c.stacks i).length ≤ bound

namespace BoundedEval
variable {R : Nat} {command first second yes no : Code R}
  {t u B : Nat} {a b c : Data R}

theorem final_bound (h : BoundedEval command t a b B) :
    ∀ i, (b.stacks i).length ≤ B :=
  h.space t _ le_rfl (compiled_trace h.eval 256 256)

theorem widen {B' : Nat} (h : BoundedEval command t a b B) (hle : B ≤ B') :
    BoundedEval command t a b B' :=
  ⟨h.eval,fun j q hj hq i => (h.space j q hj hq i).trans hle⟩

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

/-- General finite-call prefix transport. This is the same proof pattern
as the vendor's private lifted_call_space, but the caller has arbitrary
register capacity; the physical stack layout is still the native layout. -/
private theorem lifted_call_space {R r s l steps localBound frameBound : Nat}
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

/-- A measured source fragment retains its per-stack space bound when
called in any wider controller. Its full halt is included in the charge. -/
theorem lift_bounded {R t B : Nat} {c : SparseDFSProgram.Code}
    (h : 80 ≤ R) (d : Data R) (b : SparseDFSProgram.Data)
    (he : DFSVisit.BoundedEval c t (project h d) b B)
    (hd : ∀ i, (d.stacks i).length ≤ B) :
    BoundedEval (lift h c) (t+1) d (install h d b) B := by
  have ht := compiled_halt_trace he.eval 256 256
  have hs := StructuredSpace.compiled_halt_stack_bound he.eval 256 256 he.space
  have hspace := lifted_call_space (compiled c 256 256) (regs h)
    (Function.Embedding.refl (Fin 1220)) d ht hs hd
  refine ⟨eval_liftCommand_from_state c 256 256 (regs h) id d
    (regs h).injective Function.injective_id he.eval,?_⟩
  have hself : embedState (regs h) (Function.Embedding.refl (Fin 1220)) d
      (project h d) = d := install_project h d
  rw [hself, max_self] at hspace
  exact hspace

/-- The source's initial-prefix bound includes every unchanged stack,
so the wide call needs no additional storage premise. -/
theorem lift_bounded_of_source {R t B : Nat} {c : SparseDFSProgram.Code}
    (h : 80 ≤ R) (d : Data R) (b : SparseDFSProgram.Data)
    (he : DFSVisit.BoundedEval c t (project h d) b B) :
    BoundedEval (lift h c) (t+1) d (install h d b) B := by
  apply lift_bounded h d b he
  intro i
  exact he.space 0 _ (Nat.zero_le _) (.refl _) i

/-- A genuine routine from any register/stack bank fits in the wider
controller when given fixed injective assignments. This version is used
for new producer commands and charges the actual source trace. -/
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

/-- Canonical specialization for integration. The legacy DFS remains
available at 80, while the producer can be native to the 256-register bank. -/
abbrev IntegrationData := Data 256
abbrev IntegrationCode := Code 256
theorem integrationCapacity : 80 ≤ 256 := by decide

#print axioms install_register_frame
#print axioms lift_bounded
#print axioms bounded_call
end GIR.Complexity.RegisterDFS
