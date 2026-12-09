import GIR.Complexity.Machine.RetrievalCandidateWorkspace
import GIR.Complexity.Machine.RetrievalSelection

/-! Bounded physical lookup in the copied forward assignment word. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def assignmentRegs : Fin 6 → Fin 42 := ![34,35,33,36,40,41]
def assignmentStacks : Fin 2 → Fin 48 := ![47,46]
theorem assignmentRegs_inj : Function.Injective assignmentRegs := by decide
theorem assignmentStacks_inj : Function.Injective assignmentStacks := by decide

def assignmentLookup : Code :=
  .seq (RecordPrograms.atom (.set 40 true))
  (.seq (RecordPrograms.atom (.set 41 true))
  (.seq (liftCommand (.base RetrievalSelection.command) 0 1 assignmentRegs assignmentStacks)
        (.call (StackRoutines.clearProgram 46 34 35))))

/-- The selected assignment bit is read from the physical input, and both
consumed lookup stacks are cleared. All other stacks and all registers
outside the lookup port map are preserved. -/
theorem assignmentLookup_eval (a : Data) (i : Nat) (bits : List Bool)
    (hi : i < bits.length) (h47 : a.stacks 47 = List.replicate i true)
    (h46 : a.stacks 46 = bits) :
    ∃ b, Eval assignmentLookup (4*i+12+2*(bits.drop (i+1)).length) a b ∧
      b.regs 33 = bits[i]! ∧ b.stacks 47 = [] ∧ b.stacks 46 = [] ∧
      (∀ j : Fin 48, j ≠ 46 → j ≠ 47 → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 42, (¬ ∃ k, assignmentRegs k = j) → b.regs j = a.regs j) := by
  let c : Data := ⟨Function.update a.regs 40 true,a.stacks⟩
  let d : Data := ⟨Function.update c.regs 41 true,c.stacks⟩
  have hc : Eval (RecordPrograms.atom (.set 40 true)) 1 a c := .base (.atom _ _)
  have hd : Eval (RecordPrograms.atom (.set 41 true)) 1 c d := .base (.atom _ _)
  let r := d.regs ∘ assignmentRegs
  have hv : projectState assignmentRegs assignmentStacks d =
      RetrievalSelection.state r (List.replicate i true) bits := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact h47
      · exact h46
  have h4 : r 4 = true := by simp [r,d,c,assignmentRegs]
  have h5 : r 5 = true := by simp [r,d,assignmentRegs]
  obtain ⟨q,hq,hsel,hq0,hq1,_,_⟩ := RetrievalSelection.command_eval r i bits hi
  have he : Eval (.base RetrievalSelection.command) (4*i+6)
      (projectState assignmentRegs assignmentStacks d) q := by
    rw [hv]; exact .base hq
  let e := embedState assignmentRegs assignmentStacks d q
  have hrun := eval_liftCommand_from_state (.base RetrievalSelection.command) 0 1
    assignmentRegs assignmentStacks d assignmentRegs_inj assignmentStacks_inj he
  have he46 : e.stacks 46 = bits.drop (i+1) :=
    (embedState_stack assignmentRegs assignmentStacks d q assignmentStacks_inj 1).trans hq1
  let b : Data := ⟨readRegs e.regs 34 35 none,StackRoutines.clearStacks 46 e.stacks⟩
  have hb := ListRegisterProgram.clear_run (46 : Fin 48) (34 : Fin 42) 35 e.regs e.stacks
  rw [he46] at hb
  have hclear : Eval (.call (StackRoutines.clearProgram 46 34 35))
      (2*(bits.drop (i+1)).length+3) e b := .call _ hb
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · rw [show 4*i+12+2*(bits.drop (i+1)).length =
      1+(1+((4*i+6+1)+(2*(bits.drop (i+1)).length+3))) by omega]
    exact hc.seq (hd.seq (hrun.seq hclear))
  · change readRegs e.regs 34 35 none 33 = _
    rw [StackRoutines.readRegs_frame _ _ _ _ _ (by decide) (by decide)]
    change e.regs (assignmentRegs 2) = _
    rw [embedState_register assignmentRegs assignmentStacks d q assignmentRegs_inj 2,hsel,h4,h5]
    cases bits[i]! <;> rfl
  · exact (StackRoutines.clearStacks_frame 46 47 e.stacks (by decide)).trans
      ((embedState_stack assignmentRegs assignmentStacks d q assignmentStacks_inj 0).trans hq0)
  · exact StackRoutines.clearStacks_src 46 e.stacks
  · intro j hj hk
    rw [show b.stacks j = e.stacks j from StackRoutines.clearStacks_frame 46 j e.stacks hj]
    apply embedState_stack_frame
    rintro ⟨k,hk'⟩
    fin_cases k
    · exact hk hk'.symm
    · exact hj hk'.symm
  · intro j hj
    have h34 : j ≠ 34 := by intro h; subst j; exact hj ⟨0,rfl⟩
    have h35 : j ≠ 35 := by intro h; subst j; exact hj ⟨1,rfl⟩
    have h40 : j ≠ 40 := by intro h; subst j; exact hj ⟨4,rfl⟩
    have h41 : j ≠ 41 := by intro h; subst j; exact hj ⟨5,rfl⟩
    change readRegs e.regs 34 35 none j = _
    rw [StackRoutines.readRegs_frame _ _ _ _ _ h34 h35,
      embedState_register_frame assignmentRegs assignmentStacks d q j hj]
    simp [d,c,h40,h41]

#print axioms assignmentLookup_eval
end GIR.Complexity.RetrievalCandidateTraversal
