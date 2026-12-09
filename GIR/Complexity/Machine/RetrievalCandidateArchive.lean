import GIR.Complexity.Machine.RetrievalCandidateWorkspace
import GIR.Complexity.Machine.RetrievalCursorReload

/-! Measured archive restoration for the candidate callback. -/
namespace GIR.Complexity.RetrievalCandidateTraversal
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def restore : Code :=
  .seq (RetrievalCursorReload.reload 36 5 43 34 35)
  (.seq (RetrievalCursorReload.reload 37 15 43 34 35)
  (.seq (RetrievalCursorReload.reload 38 30 43 34 35)
  (.seq (RetrievalCursorReload.reload 39 32 43 34 35)
        (RetrievalCursorReload.reload 40 46 43 34 35))))

def archiveCost (a : Data) : Nat :=
  7*((a.stacks 36).length+(a.stacks 37).length+(a.stacks 38).length+
    (a.stacks 39).length+(a.stacks 40).length)+40

def restoredStacks (a : Data) : Fin 48 → List Bool :=
  fun i => if i = 5 then a.stacks 36 else if i = 15 then a.stacks 37
    else if i = 30 then a.stacks 38 else if i = 32 then a.stacks 39
    else if i = 46 then a.stacks 40 else a.stacks i

/-- Every reload operates on physical words; the five source archives,
output accumulator, outer record ports and remote flag are preserved. -/
theorem restore_eval (a : Data) (htmp : a.stacks 43 = [])
    (h5 : a.stacks 5 = []) (h15 : a.stacks 15 = []) (h30 : a.stacks 30 = [])
    (h32 : a.stacks 32 = []) (h46 : a.stacks 46 = []) :
    ∃ b, Eval restore (archiveCost a) a b ∧ b.stacks = restoredStacks a ∧
      (∀ i : Fin 42, i ≠ 34 → i ≠ 35 → b.regs i = a.regs i) := by
  obtain ⟨b1,he1,hs1,hr1⟩ := RetrievalCursorReload.reload_eval 36 5 43 34 35
    (by decide) (by decide) (by decide) (by decide) a (htmp)
  have htime1 : Eval (RetrievalCursorReload.reload 36 5 43 34 35)
      (7*(a.stacks 36).length+8) a b1 := by
    simpa [h5] using he1
  obtain ⟨b2,he2,hs2,hr2⟩ := RetrievalCursorReload.reload_eval 37 15 43 34 35
    (by decide) (by decide) (by decide) (by decide) b1 (by simp [hs1, htmp])
  have htime2 : Eval (RetrievalCursorReload.reload 37 15 43 34 35)
      (7*(a.stacks 37).length+8) b1 b2 := by
    simpa [h15, hs1] using he2
  obtain ⟨b3,he3,hs3,hr3⟩ := RetrievalCursorReload.reload_eval 38 30 43 34 35
    (by decide) (by decide) (by decide) (by decide) b2 (by simp [hs2, hs1, htmp])
  have htime3 : Eval (RetrievalCursorReload.reload 38 30 43 34 35)
      (7*(a.stacks 38).length+8) b2 b3 := by
    simpa [h30, hs2, hs1] using he3
  obtain ⟨b4,he4,hs4,hr4⟩ := RetrievalCursorReload.reload_eval 39 32 43 34 35
    (by decide) (by decide) (by decide) (by decide) b3 (by simp [hs3, hs2, hs1, htmp])
  have htime4 : Eval (RetrievalCursorReload.reload 39 32 43 34 35)
      (7*(a.stacks 39).length+8) b3 b4 := by
    simpa [h32, hs3, hs2, hs1] using he4
  obtain ⟨b5,he5,hs5,hr5⟩ := RetrievalCursorReload.reload_eval 40 46 43 34 35
    (by decide) (by decide) (by decide) (by decide) b4 (by simp [hs4, hs3, hs2, hs1, htmp])
  have htime5 : Eval (RetrievalCursorReload.reload 40 46 43 34 35)
      (7*(a.stacks 40).length+8) b4 b5 := by
    simpa [h46, hs4, hs3, hs2, hs1] using he5
  have he := htime1.seq (htime2.seq (htime3.seq (htime4.seq htime5)))
  refine ⟨b5,?_,?_,?_⟩
  · unfold archiveCost
    rw [show 7*((a.stacks 36).length+(a.stacks 37).length+(a.stacks 38).length+
      (a.stacks 39).length+(a.stacks 40).length)+40 =
      (7*(a.stacks 36).length+8)+((7*(a.stacks 37).length+8)+((7*(a.stacks 38).length+8)+
      ((7*(a.stacks 39).length+8)+(7*(a.stacks 40).length+8)))) by omega]
    exact he
  · funext i
    rw [hs5,hs4,hs3,hs2,hs1]
    simp only [Function.update_apply]
    unfold restoredStacks
    by_cases h5' : i = 5 <;> by_cases h15' : i = 15 <;> by_cases h30' : i = 30 <;>
      by_cases h32' : i = 32 <;> by_cases h46' : i = 46 <;> simp_all
  · intro i hi hj
    rw [hr5,StackRoutines.readRegs_frame _ _ _ _ _ hi hj,
      hr4,StackRoutines.readRegs_frame _ _ _ _ _ hi hj,
      hr3,StackRoutines.readRegs_frame _ _ _ _ _ hi hj,
      hr2,StackRoutines.readRegs_frame _ _ _ _ _ hi hj,
      hr1,StackRoutines.readRegs_frame _ _ _ _ _ hi hj]

#print axioms restore_eval
end GIR.Complexity.RetrievalCandidateTraversal
