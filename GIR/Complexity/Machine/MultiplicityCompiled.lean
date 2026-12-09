import GIR.Complexity.Machine.MultiplicityMachine
import GIR.Complexity.Representation.MultiplicityWord
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Bridge the finite-stack trace to the already proved multiplicity
receipt, and reuse the generic primitive compiler and prefix-space bounds.
This is still a preloaded two-port command, not a DFS leaf implementation. -/
namespace GIR.Complexity.MultiplicityMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram BinaryArithmetic

theorem program_restores (u : Nat) (c : Config) (w rest : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = List.replicate u true ++ false :: rest)
    (hw : c.stacks 1 = w) (hcan : MultiplicityWord.Canonical w) :
    ∃ d : Config, RunsIn program (6*u+8) c d ∧ d.pc = none ∧
      d.stacks 0 = rest ∧ d.regs 1 = true ∧
      toNat (d.stacks 1) = 2^u * toNat w ∧
      MultiplicityWord.Canonical (d.stacks 1) ∧
      (d.stacks 1).length ≤ u+w.length := by
  have hn : w ≠ [] := by
    rcases hcan with h | ⟨p,h⟩
    · simp [h]
    · simp [h]
  obtain ⟨d, ht, hhalt, hs, hout, hok⟩ := program_runs_linear u c w rest hp hh hw hn
  let receipt : MultiplicityWord.Receipt := ⟨d.stacks 1, rest, u+1⟩
  have hr : MultiplicityWord.restore (List.replicate u true ++ false :: rest) w =
      some receipt := by
    rw [MultiplicityWord.restore_header]
    simp [receipt, hout]
  exact ⟨d, ht, hhalt, hs, hok,
    MultiplicityWord.restore_value u rest w receipt hr,
    MultiplicityWord.restore_canonical u rest w receipt hcan hr,
    (MultiplicityWord.restore_length_visits u rest w receipt hr).1⟩

/-- Every prefix with at most the successful trace budget has linear
Boolean-stack storage growth, by the existing generic per-step theorem. -/
theorem prefix_space (u j : Nat) (c d : Config) (hj : j ≤ 6*u+8)
    (ht : Trace program j c d) : dataBits d ≤ dataBits c + (6*u+8) :=
  (trace_dataBits program ht).trans (Nat.add_le_add_left hj _)

/-- Reuse the existing finite-alphabet primitive-machine compiler. Its
overhead is a constant of this fixed eleven-label program. -/
theorem primitive_restores (u : Nat) (c : Config) (w rest : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = List.replicate u true ++ false :: rest)
    (hw : c.stacks 1 = w) (hcan : MultiplicityWord.Canonical w) :
    ∃ d : Config,
      Computation.RunsIn (primitive program).step (primitiveOverhead program * (6*u+8))
        (primitiveCfg program c) (primitiveCfg program d) ∧
      d.pc = none ∧ d.stacks 0 = rest ∧ d.regs 1 = true ∧
      toNat (d.stacks 1) = 2^u * toNat w ∧
      MultiplicityWord.Canonical (d.stacks 1) ∧
      (d.stacks 1).length ≤ u+w.length := by
  obtain ⟨d, ht, hrest⟩ := program_restores u c w rest hp hh hw hcan
  exact ⟨d, primitive_execution program ht, hrest⟩

#print axioms program_restores
#print axioms prefix_space
#print axioms primitive_restores
end GIR.Complexity.MultiplicityMachine
