import GIR.Complexity.Representation.ScheduledBatchVolume
import OAI.Algorithms.SubexponentialSAT.StructuredProgram
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Explicit initial configuration of the 19-register, 14-stack stream
consumer. This is a preloaded representation, not its measured generator.
Only the cap, two canonical zero words and the encoded stream occupy stacks. -/
namespace GIR.Complexity.ScheduledStreamInput
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram ProgramEncoding
open ScheduledBatchMass ScheduledBatchVolume BatchVolumeArithmetic

abbrev Data := StructuredProgram.State 19 14

def base (cap : Nat) : Data :=
  ⟨fun _ => false, fun i => if i = 5 then binaryNat cap else
    if i = 7 ∨ i = 8 then binaryNat 0 else []⟩

def source (a b g n : Nat) (f : GIR.CNF.Formula) : List Bool :=
  encodeRecords ((scheduledBatches a b g n f).map ContractionBatch.Batch.payload)

def initial (a b g n : Nat) (f : GIR.CNF.Formula) : Data :=
  ⟨(base (scheduledCap a b g n)).regs,
    Function.update (base (scheduledCap a b g n)).stacks 12 (source a b g n f)⟩

theorem base_cap (cap : Nat) : (base cap).stacks 5 = binaryNat cap := by
  simp [base]

theorem base_zero (cap : Nat) : (base cap).stacks 7 = [false] ∧ (base cap).stacks 8 = [false] := by
  simp [base,binaryNat]

theorem base_scratch (cap : Nat) (i : Fin 14) (h5 : i ≠ 5) (h7 : i ≠ 7) (h8 : i ≠ 8) :
    (base cap).stacks i = [] := by
  simp [base,h5,h7,h8]

theorem base_bits (cap : Nat) : stackBits (base cap).stacks = (binaryNat cap).length+2 := by
  have hz : binaryNat 0 = [false] := rfl
  simp [stackBits,Fin.sum_univ_succ,base,hz]

theorem initial_bits (a b g n : Nat) (f : GIR.CNF.Formula) :
    stackBits (initial a b g n f).stacks = (binaryNat (scheduledCap a b g n)).length+2+(source a b g n f).length := by
  have h := stackBits_update (base (scheduledCap a b g n)).stacks 12 (source a b g n f)
  rw [base_scratch _ _ (by decide) (by decide) (by decide),base_bits] at h
  simpa [initial] using h

def volumeBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  streamBits s.width (coordinateWidth a b g n f) (scheduledBucketExponent a b g n f+1)
    (supportBound a b g n f) (batchCount a b g n f)

def timeBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  let s := preparedView (scheduledPrepared a b g n f)
  streamAllowance (upperExponent (scheduledCap a b g n)+1) s.width (coordinateWidth a b g n f)
    (scheduledBucketExponent a b g n f+1) (supportBound a b g n f) (batchCount a b g n f)

def inputBound (a b g n : Nat) (f : GIR.CNF.Formula) : Nat :=
  upperExponent (scheduledCap a b g n)+3+volumeBound a b g n f

theorem initial_bits_le (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    stackBits (initial a b g n f).stacks ≤ inputBound a b g n f := by
  have hc := binaryNat_length_le (le_two_pow_upperExponent (scheduledCap a b g n))
  have hv' : (source a b g n f).length ≤ volumeBound a b g n f :=
    scheduled_stream_length a b g n f ha hab hg hv
  rw [initial_bits]
  unfold inputBound
  omega

/-- The admitted preloaded zero-bucket state has sufficient total mass
allowance for every pending term, not just the signed sum. -/
theorem initial_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    PolynomialMachine.mass (⟨0,0⟩ : SignedTotals)+
      ContractionStream.remaining (scheduledBatches a b g n f) ≤ 2^(scheduledBucketExponent a b g n f) := by
  simpa [PolynomialMachine.mass] using scheduled_batches_mass a b g n f hg hv

theorem consumer_budget (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    4+ContractionStream.budget (binaryNat (scheduledCap a b g n)) (scheduledBucketExponent a b g n f)
      (scheduledBatches a b g n f) ≤ timeBound a b g n f :=
  scheduled_stream_allowance a b g n f ha hab hg hv

/-- Once the real consumer supplies its trace and existing budget, the
scheduled input and time inequalities give a uniform all-prefix stack
bound. The hypothesis is a trace of the actual fixed finite program, not
an assumed implementation of the generator. -/
theorem trace_resources (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (p : Program 19 14 l) (t : Nat)
    (ht : t ≤ 4+ContractionStream.budget (binaryNat (scheduledCap a b g n))
      (scheduledBucketExponent a b g n f) (scheduledBatches a b g n f)) :
    t ≤ timeBound a b g n f ∧
    ∀ j c, j ≤ t → Trace p j ((initial a b g n f).withPC (some p.entry)) c →
      dataBits c ≤ inputBound a b g n f+timeBound a b g n f := by
  have hT := Nat.le_trans ht (consumer_budget a b g n f ha hab hg hv)
  have hI := initial_bits_le a b g n f ha hab hg hv
  refine ⟨hT,?_⟩
  intro j c hj htrace
  have h := trace_dataBits p htrace
  change dataBits c ≤ stackBits (initial a b g n f).stacks+j at h
  omega

#print axioms base_cap
#print axioms base_zero
#print axioms base_scratch
#print axioms base_bits
#print axioms initial_bits
#print axioms initial_bits_le
#print axioms initial_mass
#print axioms consumer_budget
#print axioms trace_resources
end GIR.Complexity.ScheduledStreamInput
