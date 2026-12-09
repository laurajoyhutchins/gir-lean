import GIR.Complexity.Machine.ScheduledStreamInput
import GIR.Complexity.Machine.ContractionStream

/-! Connect the existing fixed contraction-stream machine to its actual
scheduled input and the verified numeric envelopes. No generator is
charged here: the whole encoded stream is preloaded on stack 12. -/
namespace GIR.Complexity.ScheduledStreamExecution
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open ScheduledBatchMass ScheduledStreamInput

theorem base_totals (cap : Nat) :
    ContractionStream.totals (base cap) = ⟨0,0⟩ := rfl

theorem base_ready (cap : Nat) :
    ContractionStream.ready (binaryNat cap) (base cap) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact base_cap cap
  · rw [PolynomialMachine.canonical_iff]
    change (base cap).stacks 7 = binaryNat (ContractionStream.totals (base cap)).positive ∧
      (base cap).stacks 8 = binaryNat (ContractionStream.totals (base cap)).negative
    rw [base_totals]
    exact ⟨rfl,rfl⟩
  · intro i hi
    fin_cases i <;> simp [ContractionStream.localState,ContractionStream.stackMap,base] at hi ⊢
  · exact base_scratch cap 0 (by decide) (by decide) (by decide)

/-- The independently qualified initial state is exactly the state used
by the record iterator with empty suffix and false initial flags. -/
theorem initial_eq (a b g n : Nat) (f : GIR.CNF.Formula) :
    initial a b g n f =
      RecordPrograms.state ContractionStream.ports (base (scheduledCap a b g n)) false false false
        (source a b g n f) [] := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i <;> simp [ScheduledStreamInput.initial,base,RecordPrograms.state,ContractionStream.ports]
  · funext i
    fin_cases i <;> simp [ScheduledStreamInput.initial,base,RecordPrograms.state,ContractionStream.ports]

theorem initial_bounded (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ContractionStream.bounded (binaryNat (scheduledCap a b g n)) (scheduledBucketExponent a b g n f)
      (scheduledBatches a b g n f) (base (scheduledCap a b g n)) := by
  refine ⟨base_ready _,?_⟩
  rw [base_totals]
  exact initial_mass a b g n f hg hv

/-- Actual stream consumption, with exact signed scheduled result. This
does not yet identify the result with the unsigned raw-CNF count or
construct the preloaded input on a machine. -/
theorem execution (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ∃ t e, t ≤ timeBound a b g n f ∧
      Trace ContractionStream.program t
        ((initial a b g n f).withPC (some ContractionStream.program.entry)) (e.withPC none) ∧
      (ContractionStream.totals e).value = (scheduledTotals a b g n f).value ∧
      PolynomialMachine.canonical (ContractionStream.localState e) ∧
      PolynomialMachine.mass (ContractionStream.totals e) ≤ 2^(scheduledBucketExponent a b g n f) ∧
      e.stacks 12 = [] ∧ e.stacks 13 = [] ∧
      ∀ j c, j ≤ t → Trace ContractionStream.program j
        ((initial a b g n f).withPC (some ContractionStream.program.entry)) c →
        dataBits c ≤ inputBound a b g n f+timeBound a b g n f := by
  let cap := scheduledCap a b g n
  let B := scheduledBucketExponent a b g n f
  let bs := scheduledBatches a b g n f
  obtain ⟨t,next,ht,hb,hval,htrace,_⟩ := ContractionStream.program_execution (binaryNat cap) B bs (base cap)
    (initial_bounded a b g n f hg hv) [] false false false
  let e := RecordPrograms.state ContractionStream.ports next false true false [] []
  have hloc : ContractionStream.localState e = ContractionStream.localState next :=
    ContractionStream.state_local next false true false [] []
  have htot : ContractionStream.totals e = ContractionStream.totals next := by
    unfold ContractionStream.totals
    rw [hloc]
  have hstart : RecordPrograms.state ContractionStream.ports (base cap) false false false
      (encodeRecords (bs.map ContractionBatch.Batch.payload) ++ []) [] = initial a b g n f := by
    rw [List.append_nil]
    exact (initial_eq a b g n f).symm
  rw [hstart] at htrace
  obtain ⟨htime,hspace⟩ := trace_resources a b g n f ha hab hg hv ContractionStream.program t ht
  refine ⟨t,e,htime,htrace,?_,?_,?_,?_,?_,hspace⟩
  · rw [htot,hval,base_totals,BatchRecordModel.binaryNat_toNat]
    simp only [SignedTotals.value,Int.ofNat_zero,Int.sub_zero,Int.zero_add]
    exact scheduled_batches_value a b g n f
  · rw [hloc]
    exact hb.1.1.2.1
  · rw [htot]
    have hm := hb.2
    simpa [ContractionStream.remaining] using hm
  · simp [e,RecordPrograms.state,ContractionStream.ports]
  · simp [e,RecordPrograms.state,ContractionStream.ports]

#print axioms base_totals
#print axioms base_ready
#print axioms initial_eq
#print axioms initial_bounded
#print axioms execution
end GIR.Complexity.ScheduledStreamExecution
