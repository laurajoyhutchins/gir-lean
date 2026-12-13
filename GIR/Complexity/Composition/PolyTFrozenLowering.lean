import GIR.Complexity.Composition.ContractMachine
import GIR.Complexity.Composition.ContractAnswer
import ToTuring.Lib.List3
import StepMachines.Prog.Stepped

/-! Compose the same certified typed counter with canonical answer production,
then the existing host, the output reader, and the Boolean-only numbering.
The compiler chooses one machine before any uniformity rate is quantified. -/
namespace GIR.Complexity.PolyTFrozenLowering
open Groundwork Stepped TM Turing GIR.Contract.V1 ContractAnswer
set_option maxHeartbeats 1500000

private theorem answerOut_poly : PolyT (fun b : Option Nat => b.map answer) := by
  have h : PolyT (fun b : Option Nat => b.elim none (fun n => some (answer n))) :=
    PolyT.optionElim PolyT.id' (PolyT.const none) (PolyT.some' (PolyT.comp answer_poly PolyT.id'.snd))
  exact h.congr fun b => by cases b <;> rfl

@[instance_reducible] def answerCompiler (M : Stepped Word Nat) [IsPolyT M] : IsPolyT (M.mapOut answer) where
  enc := IsPolyT.enc (M := M)
  carried := IsPolyT.carried (M := M)
  init := IsPolyT.init (M := M)
  step := IsPolyT.step (M := M)
  out := by
    change PolyT (fun s : M.σ => (M.out s).map answer)
    exact PolyT.comp answerOut_poly (IsPolyT.out (M := M))

theorem exists_compiled_program_with_polynomial_overhead (M : Stepped Word Nat) [IsPolyT M] :
    ∃ (P : Program) (a c : Nat), ∀ (x : Word) (T S b : Nat), M.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (a*(T+1)*(x.length+S+1)^c) := by
  let _ := answerCompiler M
  obtain ⟨H,c,hH⟩ := exists_frag_result (M.mapOut answer)
  refine ⟨ContractMachine.numbered (H.seq WordOutput.output),5*c+2,c,?_⟩
  intro x T S b h
  obtain ⟨hr,hlen⟩ := hH x T S (answer b) (mapOut_runs h)
  have ho := WordOutput.output_within (wd (some (answer b)))
  rw [WordOutput.digits_some] at ho
  have hrun := hr.seq ho
  rw [show withIO (answer b) (st [] [] [] []) = withIO (encodeAnswer b) (st [] [] [] []) by rw [answer_eq]] at hrun
  apply ContractMachine.halts_within
  apply hrun.mono
  let X := x.length+S+1
  have hx : 0 < X := by dsimp [X]; omega
  have hb : 1 ≤ (T+1)*X^c := Nat.mul_pos (by omega) (Nat.pow_pos hx)
  change (c*(T+1)*X^c) + (4*(wd (some (answer b))).length+2) ≤ (5*c+2)*(T+1)*X^c
  change (wd (some (answer b))).length ≤ c*(T+1)*X^c at hlen
  have he : (5*c+2)*(T+1)*X^c =
      5*(c*(T+1)*X^c)+2*((T+1)*X^c) := by ring
  rw [he]
  omega

#print axioms exists_compiled_program_with_polynomial_overhead
end GIR.Complexity.PolyTFrozenLowering
