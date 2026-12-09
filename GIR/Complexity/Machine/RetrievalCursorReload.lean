import GIR.Complexity.Machine.RetrievalSelection

/-! Actual archive replay, including cleanup of a previous destination.
The source and temporary stack are distinct from the destination. The
cost of cleanup is explicitly charged even if it contains old work.
These routines are instantiated at fixed ports; there is no runtime
instruction parameter or host-side cursor reconstruction. -/
namespace GIR.Complexity.RetrievalCursorReload
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def reload {r s : Nat} (src dst tmp : Fin s) (value present : Fin r) : Cmd r s :=
  .seq (.call (StackRoutines.clearProgram dst value present))
    (.call (StackRoutines.copyProgram src dst tmp value present))

theorem reload_eval {r s : Nat} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst)
    (hvp : value ≠ present) (a : State r s) (htmp : a.stacks tmp = []) :
    ∃ b, Eval (reload src dst tmp value present)
      (2*(a.stacks dst).length+7*(a.stacks src).length+8) a b ∧
      b.stacks = Function.update a.stacks dst (a.stacks src) ∧
      b.regs = readRegs a.regs value present none := by
  let c : State r s := ⟨readRegs a.regs value present none,
    StackRoutines.clearStacks dst a.stacks⟩
  let b : State r s := ⟨readRegs c.regs value present none,
    StackRoutines.copyStacks src dst c.stacks⟩
  have hc : Eval (.call (StackRoutines.clearProgram dst value present))
      (2*(a.stacks dst).length+3) a c :=
    .call _ (ListRegisterProgram.clear_run dst value present a.regs a.stacks)
  have hcsrc : c.stacks src = a.stacks src :=
    StackRoutines.clearStacks_frame dst src a.stacks hsd
  have hctmp : c.stacks tmp = [] :=
    (StackRoutines.clearStacks_frame dst tmp a.stacks htd).trans htmp
  have hh := ListRegisterProgram.copy_run src dst tmp value present
    hsd hst htd hvp c.regs c.stacks hctmp
  rw [hcsrc] at hh
  have hb : Eval (.call (StackRoutines.copyProgram src dst tmp value present))
      (7*(a.stacks src).length+5) c b := .call _ hh
  refine ⟨b,?_,?_,?_⟩
  · rw [show 2*(a.stacks dst).length+7*(a.stacks src).length+8 =
      (2*(a.stacks dst).length+3)+(7*(a.stacks src).length+5) by omega]
    exact hc.seq hb
  · funext i
    by_cases hi : i = dst
    · subst i
      simp [b,c,StackRoutines.copyStacks,StackRoutines.clearStacks,hsd]
    · simp [b,c,StackRoutines.copyStacks,StackRoutines.clearStacks,hi]
  · exact StackRoutines.readRegs_reset _ _ _ _

/-- A reverse copy is produced by a preserving copy followed by a physical
transfer. This retains the original reverse mismatch word for the producer
while supplying a forward cursor for axis selection. -/
def reverseCopy {r s : Nat} (src dst tmp buf : Fin s) (value present : Fin r) : Cmd r s :=
  .seq (reload src buf tmp value present)
    (.seq (.call (StackRoutines.clearProgram dst value present))
      (.call (StackRoutines.transferProgram buf dst value present)))

theorem reverseCopy_eval {r s : Nat} (src dst tmp buf : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hsb : src ≠ buf) (hst : src ≠ tmp)
    (hbd : buf ≠ dst) (htb : tmp ≠ buf) (htd : tmp ≠ dst)
    (hvp : value ≠ present) (a : State r s) (htmp : a.stacks tmp = []) :
    ∃ b, Eval (reverseCopy src dst tmp buf value present)
      (2*(a.stacks buf).length+2*(a.stacks dst).length+10*(a.stacks src).length+14) a b ∧
      b.stacks = Function.update (Function.update a.stacks buf []) dst (a.stacks src).reverse ∧
      b.regs = readRegs a.regs value present none := by
  obtain ⟨c,hc,hcs,hcr⟩ := reload_eval src buf tmp value present hsb hst htb hvp a htmp
  have hcd : c.stacks dst = a.stacks dst := by simp [hcs,Ne.symm hbd]
  have hcb : c.stacks buf = a.stacks src := by simp [hcs]
  let d : State r s := ⟨readRegs c.regs value present none,
    StackRoutines.clearStacks dst c.stacks⟩
  let b : State r s := ⟨readRegs d.regs value present none,
    StackRoutines.transferStacks buf dst d.stacks⟩
  have hclear := ListRegisterProgram.clear_run dst value present c.regs c.stacks
  rw [hcd] at hclear
  have hd : Eval (.call (StackRoutines.clearProgram dst value present))
      (2*(a.stacks dst).length+3) c d := .call _ hclear
  have hdb : d.stacks buf = a.stacks src :=
    (StackRoutines.clearStacks_frame dst buf c.stacks hbd).trans hcb
  have htransfer := ListRegisterProgram.transfer_run buf dst value present hbd hvp d.regs d.stacks
  rw [hdb] at htransfer
  have hb : Eval (.call (StackRoutines.transferProgram buf dst value present))
      (3*(a.stacks src).length+3) d b := .call _ htransfer
  refine ⟨b,?_,?_,?_⟩
  · rw [show 2*(a.stacks buf).length+2*(a.stacks dst).length+10*(a.stacks src).length+14 =
      (2*(a.stacks buf).length+7*(a.stacks src).length+8)+
      ((2*(a.stacks dst).length+3)+(3*(a.stacks src).length+3)) by omega]
    exact hc.seq (hd.seq hb)
  · funext i
    by_cases hi : i = dst
    · subst i
      simp [b,d,StackRoutines.transferStacks,StackRoutines.clearStacks,hcs,hbd]
    · by_cases hj : i = buf
      · subst i
        simp [b,d,StackRoutines.transferStacks,StackRoutines.clearStacks,hcs,hbd]
      · simp [b,d,StackRoutines.transferStacks,StackRoutines.clearStacks,hcs,hi,hj]
  · change readRegs (readRegs c.regs value present none) value present none = _
    rw [StackRoutines.readRegs_reset,hcr,StackRoutines.readRegs_reset]

#print axioms reload_eval
#print axioms reverseCopy_eval
end GIR.Complexity.RetrievalCursorReload
