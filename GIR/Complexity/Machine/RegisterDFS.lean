import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSNative
import GIR.Complexity.Machine.RegisterDFSProjection

/-! Register-parametric physical DFS. Keep the pinned 80-register controller
and its verified routines unchanged; invoke their compiled tables at fixed
injective register ports. The leaf itself is native to the full register
capacity. Every additional subroutine return is charged. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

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
