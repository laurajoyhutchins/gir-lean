import GIR.Complexity.Machine.RegisterDFSCore
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! A measured physical copy with an independently bounded caller frame. -/
namespace GIR.Complexity.LeafReduction
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open BitProgram StructuredCalls
open GIR.Complexity.RegisterDFS (BoundedEval bounded_call)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80
private def registers (r : Nat) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

def copyAt (ports : Fin 3 ↪ Fin 1220) : Code :=
  .call (ProgramLinking.liftProgram (StackRoutines.copyProgram (0 : Fin 3) 1 2
    (0 : Fin 2) 1) (registers 2 (by decide)) ports)

/-- Actual copy, charging only the source word and its own scratch.
In particular, a large preserved pending frontier does not increase
the local prefix-space requirement. -/
theorem copyAt_execution (ports : Fin 3 ↪ Fin 1220) (d : Data) (bound : Nat)
    (h1 : d.stacks (ports 1) = []) (h2 : d.stacks (ports 2) = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : 8*(d.stacks (ports 0)).length+5 ≤ bound) :
    ∃ e, BoundedEval (copyAt ports) (7*(d.stacks (ports 0)).length+5) d e bound ∧
      e.stacks (ports 1) = d.stacks (ports 0) ∧
      (∀ i, i ≠ ports 1 → e.stacks i = d.stacks i) := by
  let reg := registers 2 (by decide)
  let a := projectState reg ports d
  let p := StackRoutines.copyProgram (0 : Fin 3) 1 2 (0 : Fin 2) 1
  let b : StructuredProgram.State 2 3 :=
    ⟨readRegs a.regs 0 1 none, StackRoutines.copyStacks 0 1 a.stacks⟩
  have ht : Trace p (7*(d.stacks (ports 0)).length+5)
      (a.withPC (some p.entry)) (b.withPC none) :=
    ListRegisterProgram.copy_run 0 1 2 0 1 (by decide) (by decide) (by decide) (by decide)
      a.regs a.stacks h2
  have hbits : dataBits (a.withPC (some p.entry)) = (d.stacks (ports 0)).length := by
    change stackBits a.stacks = _
    simp [stackBits, Fin.sum_univ_succ, a, projectState, h1,h2]
  have hlocal : ∀ j q, j ≤ 7*(d.stacks (ports 0)).length+5 →
      Trace p j (a.withPC (some p.entry)) q → ∀ i, (q.stacks i).length ≤ bound := by
    intro j q hj hq i
    have h := StructuredSpace.local_stack_bound p hbits.le j q hj hq i
    exact h.trans (by omega)
  let e := embedState reg ports d b
  refine ⟨e,bounded_call p reg ports d b ht hlocal hbound,?_,?_⟩
  · rw [show e.stacks (ports 1) = b.stacks 1 from embedState_stack reg ports d b ports.injective 1]
    simp [b, StackRoutines.copyStacks_dst, a, projectState, h1]
  · intro i hi
    by_cases hex : ∃ j, ports j = i
    · obtain ⟨j,rfl⟩ := hex
      rw [show e.stacks (ports j) = b.stacks j from embedState_stack reg ports d b ports.injective j]
      have hj : j ≠ 1 := fun h => hi (congrArg ports h)
      exact StackRoutines.copyStacks_frame 0 1 j a.stacks hj
    · exact embedState_stack_frame reg ports d b i hex

#print axioms copyAt_execution
end GIR.Complexity.LeafReduction
