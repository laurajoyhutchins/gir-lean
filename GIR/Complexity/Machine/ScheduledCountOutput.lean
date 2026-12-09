import GIR.Complexity.Machine.ScheduledStreamExecution
import GIR.Complexity.Machine.CountOutputTape
import GIR.Counting.ModelCountEquality

/-! Exact canonical count from the actual preloaded scheduled batch stream.
The producer of that input remains a separate measured obligation.
The consumer and unsigned finalizer run as one fixed command; no per-batch
nonnegativity premise, free state conversion, or reference enumeration. -/
namespace GIR.Complexity.ScheduledCountOutput
open GIR.Counting GIR.Geography GIR.Scheme GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open ScheduledStreamInput ScheduledBatchMass

abbrev Data := ContractionStream.Data
abbrev Code := ContractionStream.Code

def finish : Code := .call
  (ProgramLinking.liftProgram CountOutputMachine.program ContractionStream.regs ContractionStream.stackMap)

def command : Code := .seq ContractionStream.command finish

def program := compiled command 12 4

/-- The functional certificate supplies the global sign and exact count,
not a promise from the caller or a test of the signed difference. -/
theorem scheduled_value (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    (scheduledTotals a b g n f).value = (GIR.CNF.modelCount n f : Int) := by
  rw [scheduledTotals_value]
  exact countWithScheme_eq_modelCount _ n _ f (scheduled_scheme_valid a b g n f ha hab hg hv)

/-- The stream's actual terminal invariant supplies clean finalizer
workspace and the mass bound supplies both operand widths. -/
theorem finish_eval (cap : List Bool) (B : Nat) (d : Data)
    (hb : ContractionStream.bounded cap B [] d)
    (hn : 0 ≤ (ContractionStream.totals d).value) :
    ∃ t e, Eval finish t d e ∧ t ≤ 234*B+364 ∧
      e.stacks 4 = binaryNat (ContractionStream.totals d).value.toNat := by
  let a := ContractionStream.localState d
  have hr : CountOutputMachine.ready a := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hb.1.1.2.2 _ (by decide)
  have hm : PolynomialMachine.mass (ContractionStream.totals d) ≤ 2^B :=
    Nat.le_trans (Nat.le_add_right _ _) hb.2
  have hpos : (ContractionStream.totals d).positive ≤ 2^B := by
    unfold PolynomialMachine.mass at hm
    omega
  have hneg : (ContractionStream.totals d).negative ≤ 2^B := by
    unfold PolynomialMachine.mass at hm
    omega
  obtain ⟨h7,h8⟩ := (PolynomialMachine.canonical_iff a).mp hb.1.1.2.1
  have hl7 : (a.stacks 7).length ≤ B+1 := by
    rw [h7]
    exact binaryNat_length_le hpos
  have hl8 : (a.stacks 8).length ≤ B+1 := by
    rw [h8]
    exact binaryNat_length_le hneg
  obtain ⟨t,c,ht,hcost,hout,_⟩ := CountOutputMachine.program_execution a hr hn
  let e := embedState ContractionStream.regs ContractionStream.stackMap d c
  have hself : embedState ContractionStream.regs ContractionStream.stackMap d a = d := by
    apply embedState_eq_of_ports ContractionStream.regs ContractionStream.stackMap d d a
      (Fin.castAdd_injective 16 3) (Fin.castAdd_injective 12 2) <;> intros <;> rfl
  have he := eval_call_lifted CountOutputMachine.program ContractionStream.regs
    ContractionStream.stackMap d (Fin.castAdd_injective 16 3) (Fin.castAdd_injective 12 2) ht
  change Eval finish t (embedState ContractionStream.regs ContractionStream.stackMap d a) e at he
  rw [hself] at he
  have hout' : e.stacks 4 = c.stacks 4 :=
    embedState_stack ContractionStream.regs ContractionStream.stackMap d c (Fin.castAdd_injective 12 2) 4
  exact ⟨t,e,he,by omega,hout'.trans hout⟩

/-- The exact schedule, actual serialized input, consumer and finalizer
are connected by measured structured evaluation before compilation. -/
theorem command_eval (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ∃ t e, Eval command t (ScheduledStreamInput.initial a b g n f) e ∧
      t ≤ timeBound a b g n f+234*scheduledBucketExponent a b g n f+364 ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount n f) := by
  let cap := scheduledCap a b g n
  let B := scheduledBucketExponent a b g n f
  let bs := scheduledBatches a b g n f
  obtain ⟨t,next,ht,hb,hval,htrace⟩ := ContractionStream.command_eval (binaryNat cap) B bs (base cap)
    (ScheduledStreamExecution.initial_bounded a b g n f hg hv) [] false false false
  let d := RecordPrograms.state ContractionStream.ports next false true false [] []
  have hloc : ContractionStream.localState d = ContractionStream.localState next :=
    ContractionStream.state_local next false true false [] []
  have htot : ContractionStream.totals d = ContractionStream.totals next := by
    unfold ContractionStream.totals
    rw [hloc]
  have hready : ContractionStream.bounded (binaryNat cap) B [] d := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [hloc]; exact hb.1.1
    · simpa [d,RecordPrograms.state,ContractionStream.ports] using hb.1.2
    · rw [htot]; exact hb.2
  have hstart : RecordPrograms.state ContractionStream.ports (base cap) false false false
      (encodeRecords (bs.map ContractionBatch.Batch.payload) ++ []) [] =
        ScheduledStreamInput.initial a b g n f := by
    rw [List.append_nil]
    exact (ScheduledStreamExecution.initial_eq a b g n f).symm
  rw [hstart] at htrace
  have hcount : (ContractionStream.totals d).value = (GIR.CNF.modelCount n f : Int) := by
    rw [htot,hval,ScheduledStreamExecution.base_totals,BatchRecordModel.binaryNat_toNat]
    simp only [SignedTotals.value,Int.ofNat_zero,Int.sub_zero,Int.zero_add]
    exact (scheduled_batches_value a b g n f).trans (scheduled_value a b g n f ha hab hg hv)
  have hn : 0 ≤ (ContractionStream.totals d).value := by rw [hcount]; omega
  obtain ⟨u,e,he,hu,hout⟩ := finish_eval (binaryNat cap) B d hready hn
  have ht' := consumer_budget a b g n f ha hab hg hv
  refine ⟨t+u,e,htrace.seq he,?_,?_⟩
  · change t ≤ 3+ContractionStream.budget (binaryNat cap) B bs at ht
    change 4+ContractionStream.budget (binaryNat cap) B bs ≤ timeBound a b g n f at ht'
    change t+u ≤ timeBound a b g n f+234*B+364
    omega
  · rw [hout,hcount]; simp

/-- One actual fixed program returns the full canonical count, charging
the finalizer and outer halt. Space counts every trace prefix. -/
theorem execution (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    ∃ (t : Nat) (e : Data), Trace program t
        ((ScheduledStreamInput.initial a b g n f).withPC (some program.entry)) (e.withPC none) ∧
      t ≤ timeBound a b g n f+234*scheduledBucketExponent a b g n f+365 ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount n f) ∧
      ∀ j c, j ≤ t → Trace program j
        ((ScheduledStreamInput.initial a b g n f).withPC (some program.entry)) c →
        dataBits c ≤ inputBound a b g n f+timeBound a b g n f+
          234*scheduledBucketExponent a b g n f+365 := by
  obtain ⟨t,e,he,ht,hout⟩ := command_eval a b g n f ha hab hg hv
  have hI := initial_bits_le a b g n f ha hab hg hv
  refine ⟨t+1,e,compiled_halt_trace he 12 4,by omega,hout,?_⟩
  intro j c hj htrace
  have hs := trace_dataBits program htrace
  change dataBits c ≤ stackBits (ScheduledStreamInput.initial a b g n f).stacks+j at hs
  omega

#print axioms scheduled_value
#print axioms finish_eval
#print axioms command_eval
#print axioms execution
end GIR.Complexity.ScheduledCountOutput
