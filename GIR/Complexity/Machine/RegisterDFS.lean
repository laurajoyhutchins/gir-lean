import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSNative
import GIR.Complexity.Machine.RegisterDFSCore

/-! Register-parametric physical DFS. Keep the pinned 80-register controller
and its verified routines unchanged; invoke their compiled tables at fixed
injective register ports. The leaf itself is native to the full register
capacity. Every additional subroutine return is charged. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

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

/-- A measured source fragment retains its per-stack space bound when
called in any wider controller. Its full halt is included in the charge. -/
theorem lift_bounded {R t B : Nat} {c : SparseDFSProgram.Code}
    (h : 80 ≤ R) (d : Data R) (b : SparseDFSProgram.Data)
    (he : DFSVisit.BoundedEval c t (project h d) b B)
    (hd : ∀ i, (d.stacks i).length ≤ B) :
    BoundedEval (lift h c) (t+1) d (install h d b) B :=
  lift_bounded_registers (regs h) d b ⟨he.eval,he.space⟩

/-- The source's initial-prefix bound includes every unchanged stack,
so the wide call needs no additional storage premise. -/
theorem lift_bounded_of_source {R t B : Nat} {c : SparseDFSProgram.Code}
    (h : 80 ≤ R) (d : Data R) (b : SparseDFSProgram.Data)
    (he : DFSVisit.BoundedEval c t (project h d) b B) :
    BoundedEval (lift h c) (t+1) d (install h d b) B := by
  apply lift_bounded h d b he
  intro i
  exact he.space 0 _ (Nat.zero_le _) (.refl _) i

/-- Canonical specialization for integration. The legacy DFS remains
available at 80, while the producer can be native to the 256-register bank. -/
abbrev IntegrationData := Data 256
abbrev IntegrationCode := Code 256
theorem integrationCapacity : 80 ≤ 256 := by decide

#print axioms install_register_frame
#print axioms lift_bounded
#print axioms bounded_call
end GIR.Complexity.RegisterDFS
