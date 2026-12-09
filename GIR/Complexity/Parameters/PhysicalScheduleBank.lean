import GIR.Complexity.Parameters.ReusedSchedulePrefix
import GIR.Complexity.Parameters.PhysicalParameterWidths
import GIR.Complexity.Parameters.ParameterSelection

/-! Reuse the actual finite parameter bank rather than compute a semantic
schedule word and preload it. A destructive comparison consumes only
a copy of the double-log word and a fixed two-bit constant. -/
namespace GIR.Complexity.PhysicalScheduleBank
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ParametersProgram

abbrev inputWords := SparseBudgetProgram.inputWords

def replaceSmall : Cmd 8 32 := .seq (clearCmd 0) (loadCmd 0 [true,true])

def clamp : Cmd 8 32 :=
  .seq (copyCmd 0 1) (.seq (loadCmd 2 [true,true])
    (.seq (compareCmd 1 2) (.ite 0 replaceSmall (.base .skip))))

/-- The clamp runs on arbitrary binary words, including redundant high
zeroes and empty words. Its only output is the actual scale word. -/
theorem clamp_eval (r : Regs) (w : List Bool) :
    ∃ t rf s, Eval clamp t (state r (inputWords w)) (state rf (inputWords s)) ∧
      toNat s = max 3 (toNat w) ∧ s.length ≤ w.length+2 ∧
      t ≤ 20*(w.length+3) := by
  let W := inputWords w
  let W1 := Function.update W 1 w
  let W2 := Function.update W1 2 [true,true]
  obtain ⟨r1,h1⟩ := copy_eval r W 0 1 (by decide) (by simp [W,inputWords,SparseBudgetProgram.inputWords])
  have hW0 : W 0 = w := rfl
  have hW1 : W1 = Function.update W 1 (W 0) := by rw [hW0]
  rw [← hW1] at h1
  obtain ⟨r2,h2⟩ := load_eval r1 W1 2 [true,true]
    (by simp [W1,W,inputWords,SparseBudgetProgram.inputWords])
  obtain ⟨r3,h3,hcmp⟩ := compare_eval r2 W2 1 2 (by decide)
  have hframe : Function.update (Function.update W2 1 []) 2 [] = W := by
    funext i
    fin_cases i <;> simp [W2,W1,W,inputWords,SparseBudgetProgram.inputWords]
  rw [hframe] at h3
  have hL1 : W2 1 = w := by simp [W2,W1]
  have hL2 : W2 2 = [true,true] := by simp [W2]
  rw [hW0] at h1
  rw [hL1,hL2] at h3 hcmp
  have hval : r3 0 = true ↔ toNat w < 3 := by
    simpa [W2,W1,toNat,bitVal] using hcmp
  by_cases hsmall : toNat w < 3
  · have hflag := hval.mpr hsmall
    obtain ⟨r4,h4⟩ := clear_eval r3 W 0
    let W0 := Function.update W 0 []
    obtain ⟨rf,h5⟩ := load_eval r4 W0 0 [true,true] (by simp [W0])
    have hend : Function.update W0 0 [true,true] = inputWords [true,true] := by
      funext i
      fin_cases i <;> simp [W0,W,inputWords,SparseBudgetProgram.inputWords]
    rw [hend] at h5
    have hrep : Eval replaceSmall (2*w.length+3+4) (state r3 W)
        (state rf (inputWords [true,true])) := by
      simpa [replaceSmall,W0,hW0] using h4.seq h5
    refine ⟨_,rf,[true,true],?_,?_,by simp; omega,?_⟩
    · have he := Eval.ite_true hflag hrep
      exact h1.seq (h2.seq (h3.seq he))
    · rw [Nat.max_eq_left (by omega : toNat w ≤ 3)]
      decide
    · have hmax : max w.length 2 ≤ w.length+2 := max_le (by omega) (by omega)
      omega
  · have hflag : r3 0 = false := by
      cases h : r3 0
      · rfl
      · exact False.elim (hsmall (hval.mp h))
    refine ⟨_,r3,w,?_,?_,by omega,?_⟩
    · exact h1.seq (h2.seq (h3.seq (Eval.ite_false hflag (Eval.base (StructuredProgram.Eval.skip _)))))
    · exact (Nat.max_eq_right (by omega : 3 ≤ toNat w)).symm
    · have hmax : max w.length 2 ≤ w.length+2 := max_le (by omega) (by omega)
      omega

#print axioms clamp_eval
end GIR.Complexity.PhysicalScheduleBank
