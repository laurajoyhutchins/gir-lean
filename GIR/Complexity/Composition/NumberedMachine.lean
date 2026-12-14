import GIR.Complexity.Composition.NumberedAssignmentCompiler
import GIR.Complexity.Composition.PolyTConcreteLeafResources
import GIR.Complexity.Composition.CompiledStackSpace

/-! Closed data-valued compiler for the existing GIR word counter.
No executable transition is obtained from a choice of a propositional witness. -/
namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1

def concreteContractionNumbered : NumberedStepped PolyTContractionRun.machine :=
  PolyTContractionRun.contraction_numbered PolyTAssignmentFactors.assignmentStep_numbered

def concreteDenseNumbered : NumberedStepped PolyTLeafRun.preparedCounter :=
  PolyTDenseTraversal.body_numbered PolyTContractionRun.machine concreteContractionNumbered

/-- The actual assignment compiler supplies the local mass allowance.
The witness is computational data, not a choice of a PolyT proof. -/
def concretePreparedStorageBound : Nat → Nat :=
  PolyTDenseTraversal.preparedStorageBound
    (PolyTContractionRun.incrementAllowance PolyTAssignmentFactors.assignmentStep_numbered.witness)

def concretePreparedStorageWitness : PBWitness concretePreparedStorageBound :=
  PolyTDenseTraversal.preparedStorageWitness _
    (PolyTContractionRun.incrementAllowanceWitness PolyTAssignmentFactors.assignmentStep_numbered.witness)

open GIR.Counting GIR.RobustRetrieval in
theorem concretePreparedCounter_runs (p : GIR.Geography.Prepared) (c E : Nat)
    (hn : p.keys.Nodup) (hk : ∀ u ∈ p.keys, weight u ≤ p.d)
    (hd : PolyTDenseTraversal.PhysicalDimensions (PolyTPreparationRun.encodePrepared p,c) E) :
    (PolyTDenseTraversal.body PolyTContractionRun.machine).Runs (PolyTPreparationRun.encodePrepared p,c)
      (PolyTDenseTraversal.preparedTimeBound E) (concretePreparedStorageBound E)
      (countWithScheme (GIR.Geography.preparedView p) c).toNat :=
  PolyTDenseTraversal.preparedCounter_runs_with_increment _
    (PolyTContractionRun.incrementAllowance_sound PolyTAssignmentFactors.assignmentStep_numbered.witness)
    p c E hn hk hd

open PolyTLeafRun PolyTOccurrenceRun in
/-- The scheduled leaf now consumes the independent storage degree. -/
def concreteDenseCounterWitness (C : Nat) :
    ExactTimeSpaceWitness preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase :=
  denseCounterWitness C (PolyTDenseTraversal.concreteScheduledDimensionsWitness C)
    (EncodedSize.witnessSizePolynomial preparationInput_numbered.witness)
    (EncodedSize.witnessSize_sound preparationInput_numbered.witness)
    concretePreparedStorageBound concretePreparedStorageWitness.scale
    concretePreparedStorageWitness.degree concretePreparedStorageWitness.le_separate
    (fun p c E hn hk hd => concretePreparedCounter_runs p c E hn hk hd)

open PolyTLeafRun PolyTOccurrenceRun in
theorem concreteDenseCounter_subexponential (C : Nat) :
    ExactSubexponentialTimeSpaceOn preparedCounter (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase :=
  (concreteDenseCounterWitness C).toUniform

open PolyTLeafRun PolyTOccurrenceRun in
theorem concreteGeographicLeaf_subexponential (C : Nat) :
    ExactSubexponentialTimeSpaceOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  leaf_exact_subexponential_of_dense_bound_split preparedCounter C
    (concreteDenseCounter_subexponential C)

def concreteLeafNumbered : NumberedStepped PolyTLeafRun.geographicLeaf :=
  PolyTLeafRun.concreteLeaf_numbered concreteDenseNumbered

def concreteWordCounterNumbered : NumberedStepped PolyTContractCounter.wordCounter :=
  assembleWordCounter (PolyTDFS.concreteCounter_numbered concreteLeafNumbered)

/-- The complete numbered program, with no remaining compiler argument. -/
def executableMachine : Program :=
  assembleFromContraction concreteContractionNumbered

theorem executableMachine_accepts : Accepts executableMachine :=
  assembleFromContraction_accepts concreteContractionNumbered

/-- Same typed word counter, with the propagated independent leaf bound. -/
theorem concreteWordCounter_subexponential :
    ExactSubexponentialTimeSpaceOn PolyTContractCounter.wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) :=
  PolyTContractCounter.wordCounter_exact_subexponential_on_width3_of_raw
    (PolyTDFS.sparsifiedCounter_exact_subexponential_on_rawCNF_of_counter
      (PolyTDFS.sparsifiedCounter_exact_subexponential_of_leaf
        (concreteGeographicLeaf_subexponential (4*256^2))))

/-- The numbered host of the existing executable machine, not a second
compiler. Resource fields can be projected without enumerating labels. -/
def concreteHostWitness : Witness
    (PolyTContractCounter.wordCounter.mapOut GIR.Complexity.ContractAnswer.answer) :=
  Witness.ofNumbered (concreteWordCounterNumbered.mapOut GIR.Complexity.ContractAnswer.answer_numbered)

theorem concreteHost_program_eq : program concreteHostWitness = executableMachine := rfl

/-- Explicit compiler charge on the actual machine, with the typed time
and workspace envelopes from the strengthened resource proof. -/
theorem executableMachine_within_derived :
    ∃ (K d : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin executableMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (concreteHostWitness.resources.programTime
            (K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n))
            ((encodeCNF F).length+K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n))) := by
  rw [← concreteHost_program_eq]
  exact wordCounter_within_derived_of_typed concreteHostWitness concreteWordCounter_subexponential

/-- All phase allowances for a supplied typed run budget. Stack cells
are conservatively derived from compiled time, not independent workspace. -/
def executableMachineProfile (L T S : Nat) : CompiledStackSpace.ComplexityProfile :=
  CompiledStackSpace.profile concreteHostWitness L T S

/-- Normal form of the actual compiled time allowance. The compiler
coefficient and degree stay as data projections; no evaluation or
choice of a common exponent is needed. -/
theorem executableMachine_uniform_time_envelope :
    ∃ (K d : Nat) (H G : Nat → Nat),
      SublinearExponent H ∧ SublinearExponent G ∧
      ∀ F : CNF, width3 F →
        HaltsWithin executableMachine (encodeCNF F) (encodeAnswer (cnfCount F))
          (concreteHostWitness.overheadPolynomial.scale *
            (K+1)^(concreteHostWitness.overheadPolynomial.degree+1) *
            (F.n+(encodeCNF F).length+3)^((d+1)*(concreteHostWitness.overheadPolynomial.degree+1)) *
            2^(H F.n+concreteHostWitness.overheadPolynomial.degree*G F.n)) := by
  obtain ⟨K,d,H,G,hH,hG,hr⟩ := executableMachine_within_derived
  refine ⟨K,d,H,G,hH,hG,?_⟩
  intro F hw
  obtain ⟨run⟩ := hr F hw
  have hb := programTime_uniform_le concreteHostWitness K d F.n (encodeCNF F).length
    (K*(F.n+(encodeCNF F).length+3)^d*2^(H F.n))
    (K*(F.n+(encodeCNF F).length+3)^d*2^(G F.n)) (H F.n) (G F.n)
    le_rfl le_rfl
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans hb⟩⟩

#print axioms executableMachine_uniform_time_envelope
#print axioms executableMachine_within_derived
#print axioms concreteHost_program_eq

#print axioms concreteGeographicLeaf_subexponential
#print axioms concretePreparedCounter_runs
#print axioms concretePreparedStorageWitness
#print axioms concreteWordCounterNumbered
#print axioms executableMachine_accepts
end GIR.Complexity.ConstructiveHost
