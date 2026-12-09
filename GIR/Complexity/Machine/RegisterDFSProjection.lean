import GIR.Complexity.Machine.RegisterDFSCore

/-! Register-parametric physical DFS. Keep the pinned 80-register controller
and its verified routines unchanged; invoke their compiled tables at fixed
injective register ports. The leaf itself is native to the full register
capacity. Every additional subroutine return is charged. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def regs {R : Nat} (h : 80 ≤ R) : Fin 80 ↪ Fin R := Fin.castLEEmb h

def project {R : Nat} (h : 80 ≤ R) (d : Data R) : Data 80 :=
  projectState (regs h) id d

noncomputable def install {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : Data 80) : Data R :=
  embedState (regs h) id d a

@[simp] theorem project_stacks {R : Nat} (h : 80 ≤ R) (d : Data R) :
    (project h d).stacks = d.stacks := rfl

@[simp] theorem project_reg {R : Nat} (h : 80 ≤ R) (d : Data R) (i : Fin 80) :
    (project h d).regs i = d.regs (regs h i) := rfl

@[simp] theorem install_stack {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : Data 80) (i : Fin 1220) :
    (install h d a).stacks i = a.stacks i :=
  embedState_stack (regs h) id d a Function.injective_id i

@[simp] theorem install_reg {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : Data 80) (i : Fin 80) :
    (install h d a).regs (regs h i) = a.regs i :=
  embedState_register (regs h) id d a (regs h).injective i

@[simp] theorem project_install {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : Data 80) : project h (install h d a) = a :=
  projectState_embed (regs h) id d a (regs h).injective Function.injective_id

@[simp] theorem install_project {R : Nat} (h : 80 ≤ R) (d : Data R) :
    install h d (project h d) = d :=
  embedState_project (regs h) id d (regs h).injective Function.injective_id

theorem install_register_frame {R : Nat} (h : 80 ≤ R) (d : Data R)
    (a : Data 80) (i : Fin R) (hi : 80 ≤ i.val) :
    (install h d a).regs i = d.regs i := by
  apply embedState_register_frame
  rintro ⟨j,rfl⟩
  exact (Nat.not_le_of_lt j.isLt) hi

/-- Compile and invoke an actual existing controller fragment. No data is
projected or installed by an executable instruction; these are assertions
about the relocated program. The final return contributes one step. -/
def lift {R : Nat} (h : 80 ≤ R) (c : Code 80) : Code R :=
  liftCommand c 256 256 (regs h) id


#print axioms install_register_frame
end GIR.Complexity.RegisterDFS
