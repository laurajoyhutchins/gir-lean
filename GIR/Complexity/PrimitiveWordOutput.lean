import GIR.Complexity.WordEqualityMachine
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-! Candidate integration with the recovered finite-alphabet compiler.
The primitive halt flag alone is only a Boolean. Preserve every encoded
stack tape, including the entire binary integer output. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open BitProgram Computation

/-- The actual compiled configuration retains the entire encoded source
stack, not just the first output bit. Its alphabet code may have width
greater than one, so this does not claim a raw binary output tape. -/
theorem primitive_stack_tape {r s l : Nat} (p : Program r s l)
    (c : BitProgram.Cfg r s l) (k : Fin s) :
    (primitiveCfg p c).tapes (StackAdapter.stackEquiv (bitMachine p) k) =
      StackMachine.dataTape (StackEncoding.encodeDataStack
        (StackAdapter.codes (bitMachine p) (StackAdapter.stackEquiv (bitMachine p) k))
        ((c.stacks k).map (StackAdapter.symbolEquiv (bitMachine p) k))) := by
  change StackMachine.dataTape (StackEncoding.encodeDataStack
    (StackAdapter.codes (bitMachine p) (StackAdapter.stackEquiv (bitMachine p) k))
    (StackAdapter.indexStacks (bitMachine p) c.stacks
      (StackAdapter.stackEquiv (bitMachine p) k))) = _
  rw [StackAdapter.indexStacks_at]

/-- This is the actual recovered primitive compiler applied to a fixed
program, not an assumed per-comparison machine cost. The initial
configuration already contains both operands and the output tail. -/
theorem wordEq_primitive_execution (r : Fin 4 → Bool) (xs ys out : List Bool) :
    ∃ c : BitProgram.Cfg 4 3 11,
      Computation.RunsIn (primitive wordEqProgram).step
        (primitiveOverhead wordEqProgram * (6*xs.length+9))
        (primitiveCfg wordEqProgram (wordEqStart r xs ys out))
        (primitiveCfg wordEqProgram c) ∧
      (primitiveCfg wordEqProgram c).state = .inl (xs == ys) ∧
      c.stacks 2 = (xs == ys)::out := by
  obtain ⟨c,hr,hpc,ho⟩ := wordEq_runsIn r xs ys out
  refine ⟨c,primitive_execution wordEqProgram hr,?_,ho⟩
  rw [primitive_halted wordEqProgram c hpc]
  change ((c.stacks 2).head?.getD false) = _
  rw [ho]
  rfl

#print axioms primitive_stack_tape
#print axioms wordEq_primitive_execution
end GIR.Complexity
