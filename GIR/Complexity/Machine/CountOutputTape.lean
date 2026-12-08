import GIR.Complexity.Machine.CountOutputMachine
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-! Retain the entire canonical count on the compiled physical tape.
The primitive halt Boolean alone is not a count representation. -/
namespace GIR.Complexity.Machine.CountOutputTape
open OAI.Algorithms.SubexponentialSAT
open BitProgram
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open TermHeaderMachine (Data)
open TermContributionMachine (totals)
open CountOutputMachine (program)

/-- The original stack is encoded on its own fixed physical tape. -/
theorem primitive_stack_tape {r s l : Nat} (p : Program r s l)
    (c : Cfg r s l) (k : Fin s) :
    (primitiveCfg p c).tapes (StackAdapter.stackEquiv (bitMachine p) k) =
      StackMachine.dataTape (StackEncoding.encodeDataStack
        (StackAdapter.codes (bitMachine p) (StackAdapter.stackEquiv (bitMachine p) k))
        ((c.stacks k).map (StackAdapter.symbolEquiv (bitMachine p) k))) := by
  change StackMachine.dataTape (StackEncoding.encodeDataStack
    (StackAdapter.codes (bitMachine p) (StackAdapter.stackEquiv (bitMachine p) k))
    (StackAdapter.indexStacks (bitMachine p) c.stacks (StackAdapter.stackEquiv (bitMachine p) k))) = _
  rw [StackAdapter.indexStacks_at]

/-- A fixed tape codec for the count word, including all bits, not just its
least significant bit. The codec is injective independently of the count. -/
noncomputable def encodeOutput (word : List Bool) : List Bool :=
  StackEncoding.encodeDataStack
    (StackAdapter.codes (bitMachine program) (StackAdapter.stackEquiv (bitMachine program) 4))
    (word.map (StackAdapter.symbolEquiv (bitMachine program) 4))

theorem encodeOutput_injective : Function.Injective encodeOutput := by
  intro a b h
  apply (List.map_injective_iff.mpr (StackAdapter.symbolEquiv (bitMachine program) 4).injective)
  exact StackEncoding.encodeDataStack_injective _ h

/-- Actual primitive execution from the compiled preloaded bucket state.
The complete canonical count is present on tape, with a fixed block codec.
Not a claim about loading these buckets from raw CNF. -/
theorem primitive_execution (d : Data) (hr : CountOutputMachine.ready d)
    (hn : 0 ≤ (totals d).value) :
    ∃ e : Data,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (117*((d.stacks 7).length+(d.stacks 8).length+1)+13))
        (primitiveCfg program (d.withPC (some program.entry)))
        (primitiveCfg program (e.withPC none)) ∧
      (primitiveCfg program (e.withPC none)).tapes
        (StackAdapter.stackEquiv (bitMachine program) 4) =
        StackMachine.dataTape (encodeOutput (binaryNat (totals d).value.toNat)) ∧
      (primitiveCfg program (e.withPC none)).state = .inl ((binaryNat (totals d).value.toNat).head?.getD false) := by
  obtain ⟨t,e,ht,hb,hw,_⟩ := CountOutputMachine.program_execution d hr hn
  refine ⟨e,BitProgram.primitive_execution program ⟨t,hb,ht⟩,?_,?_⟩
  · rw [primitive_stack_tape]
    change StackMachine.dataTape (encodeOutput (e.stacks 4)) = _
    rw [hw]
  · rw [primitive_halted program _ rfl]
    change Sum.inl ((e.stacks 4).head?.getD false) = _
    rw [hw]

#print axioms primitive_stack_tape
#print axioms encodeOutput_injective
#print axioms primitive_execution
end GIR.Complexity.Machine.CountOutputTape
