import GIR.Complexity.Composition.NumberedAssignmentCompiler
import GIR.Complexity.Composition.PolyTConcreteLeafResources
import GIR.Complexity.Composition.HostRoundSpace

/-! Closed data-valued compiler for the existing GIR word counter.
No executable transition is obtained from a choice of a propositional witness. -/
namespace GIR.Complexity.ConstructiveHost
open Groundwork GIR.Contract.V1 Stepped

/-- Compile a numbered Nat-valued counter with the canonical answer readout.
The program and its resource bound are derived from the same witnesses. -/
def compileCounter {M : Stepped Word Nat} (w : NumberedStepped M) : Program :=
  program (Witness.ofNumbered (w.mapOut GIR.Complexity.ContractAnswer.answer_numbered))

theorem compileCounter_within {M : Stepped Word Nat} (w : NumberedStepped M) :
    ∃ c : Nat, ∀ (x : Word) (T S b : Nat), M.Runs x T S b →
      HaltsWithin (compileCounter w) x (encodeAnswer b) (c*(T+1)*(x.length+S+1)^c) := by
  obtain ⟨c,hc⟩ := program_within
    (Witness.ofNumbered (w.mapOut GIR.Complexity.ContractAnswer.answer_numbered))
  refine ⟨c,?_⟩
  intro x T S b h
  have hr := hc x T S (GIR.Complexity.ContractAnswer.answer b) (Stepped.mapOut_runs h)
  rwa [GIR.Complexity.ContractAnswer.answer_eq] at hr

/-- Existential polynomial compilation is a consequence of the concrete
compiler, not an independent compiler that selects a finite program. -/
theorem exists_compiled_program_with_polynomial_overhead {M : Stepped Word Nat}
    (w : NumberedStepped M) :
    ∃ (P : Program) (a c : Nat), ∀ (x : Word) (T S b : Nat), M.Runs x T S b →
      HaltsWithin P x (encodeAnswer b) (a*(T+1)*(x.length+S+1)^c) := by
  obtain ⟨c,hc⟩ := compileCounter_within w
  exact ⟨compileCounter w,c,c,hc⟩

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
def concreteGeographicLeafWitness (C : Nat) :
    ExactTimeSpaceWitness geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  geographicLeafWitness preparedCounter C
    PolyTPreparationRun.concretePreparationUniformWitness (concreteDenseCounterWitness C)
    (EncodedSize.witnessSizePolynomial preparationInput_numbered.witness)
    (EncodedSize.witnessSize_sound preparationInput_numbered.witness)

open PolyTLeafRun PolyTOccurrenceRun in
theorem concreteGeographicLeaf_subexponential (C : Nat) :
    ExactSubexponentialTimeSpaceOn geographicLeaf (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase :=
  (concreteGeographicLeafWitness C).toUniform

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
def concreteWordCounterWitness :
    ExactTimeSpaceWitness PolyTContractCounter.wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) :=
  PolyTContractCounter.wordCounterWitness
    (PolyTDFS.sparsifiedRawWitness
      (PolyTDFS.sparsifiedCounterWitness
        (concreteGeographicLeafWitness PolyTDFS.terminalDensityCoefficient)))

theorem concreteWordCounter_subexponential :
    ExactSubexponentialTimeSpaceOn PolyTContractCounter.wordCounter width3 encodeCNF cnfCount
      CNF.n (fun F => F.n + (encodeCNF F).length + 3) :=
  concreteWordCounterWitness.toUniform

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

/-- Phase allowances and reusable compiled workspace for the same typed run.
The generic time-derived bound is retained only as a diagnostic. -/
def executableMachineProfile (L T S : Nat) : CompiledStackSpace.ComplexityProfile × Nat :=
  HostRoundSpace.workspaceProfile concreteHostWitness L T S

/-- Compiled time, normalized in the same explicit input base as the typed
counter. All parameters come from the concrete witnesses. -/
def concreteCompiledTimeCoefficient : Nat :=
  concreteHostWitness.overheadPolynomial.scale *
    (concreteWordCounterWitness.coefficient+1)^(concreteHostWitness.overheadPolynomial.degree+1)

def concreteCompiledTimeDegree : Nat :=
  (concreteWordCounterWitness.degree+1)*(concreteHostWitness.overheadPolynomial.degree+1)

def concreteCompiledTimeExponent (n : Nat) : Nat :=
  concreteWordCounterWitness.timeExponent n +
    concreteHostWitness.overheadPolynomial.degree*concreteWordCounterWitness.spaceExponent n

theorem concreteCompiledTimeExponent_sublinear :
    SublinearExponent concreteCompiledTimeExponent :=
  sublinearExponent_add concreteWordCounterWitness.timeSublinear
    (sublinearExponent_mul _ concreteWordCounterWitness.spaceSublinear)

def concreteCompiledTimeBound (F : CNF) : Nat :=
  concreteCompiledTimeCoefficient *
    (F.n+(encodeCNF F).length+3)^concreteCompiledTimeDegree *
    2^(concreteCompiledTimeExponent F.n)

theorem executableMachine_concrete_time (F : CNF) (hw : width3 F) :
    HaltsWithin executableMachine (encodeCNF F) (encodeAnswer (cnfCount F))
      (concreteCompiledTimeBound F) := by
  obtain ⟨T,S,hr,hT,hS⟩ := concreteWordCounterWitness.sound F hw
  have h := program_within_derived concreteHostWitness (encodeCNF F) T S
    (GIR.Complexity.ContractAnswer.answer (cnfCount F)) (Groundwork.Stepped.mapOut_runs hr)
  rw [concreteHost_program_eq, GIR.Complexity.ContractAnswer.answer_eq] at h
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans
    (programTime_uniform_le concreteHostWitness _ _ F.n (encodeCNF F).length T S _ _ hT hS)⟩⟩

/-- Independent Boolean stack-cell envelope. Its exponent depends only on
the typed workspace exponent, not the typed or compiled time exponent. -/
def concreteCompiledSpaceCoefficient : Nat :=
  (HostRoundSpace.workspaceCellsPolynomial concreteHostWitness).scale *
    (concreteWordCounterWitness.coefficient+1)^
      ((HostRoundSpace.workspaceCellsPolynomial concreteHostWitness).degree+1)

def concreteCompiledSpaceDegree : Nat :=
  (concreteWordCounterWitness.degree+1)*
    ((HostRoundSpace.workspaceCellsPolynomial concreteHostWitness).degree+1)

def concreteCompiledSpaceExponent (n : Nat) : Nat :=
  (HostRoundSpace.workspaceCellsPolynomial concreteHostWitness).degree*
    concreteWordCounterWitness.spaceExponent n

theorem concreteCompiledSpaceExponent_sublinear :
    SublinearExponent concreteCompiledSpaceExponent :=
  sublinearExponent_mul _ concreteWordCounterWitness.spaceSublinear

def concreteCompiledSpaceBound (F : CNF) : Nat :=
  concreteCompiledSpaceCoefficient *
    (F.n+(encodeCNF F).length+3)^concreteCompiledSpaceDegree *
    2^(concreteCompiledSpaceExponent F.n)

open Groundwork.TM Turing in
/-- The exact same halting run satisfies both normalized resource bounds.
Every reached prefix, including the input and output, is charged. -/
theorem executableMachine_concrete_resources (F : CNF) (hw : width3 F) :
    ∃ t ≤ concreteCompiledTimeBound F,
      Run (TM2.step executableMachine.m) (initList executableMachine.toFinTM2 (encodeCNF F)) t
        (haltList executableMachine.toFinTM2 (encodeAnswer (cnfCount F))) ∧
      ∀ (j : Nat) (c : CompiledStackSpace.Configuration executableMachine),
        j ≤ t →
        Run (TM2.step executableMachine.m) (initList executableMachine.toFinTM2 (encodeCNF F)) j c →
        (∑ k : Fin (executableMachine.stackMax+1), (c.stk k).length) ≤
          concreteCompiledSpaceBound F := by
  obtain ⟨T,S,hr,hT,hS⟩ := concreteWordCounterWitness.sound F hw
  obtain ⟨t,ht,hRun,hPrefix⟩ := HostRoundSpace.program_prefix_space concreteHostWitness
    (encodeCNF F) T S (GIR.Complexity.ContractAnswer.answer (cnfCount F))
    (Groundwork.Stepped.mapOut_runs hr)
  have hTime : concreteHostWitness.resources.programTime T ((encodeCNF F).length+S) ≤
      concreteCompiledTimeBound F :=
    programTime_uniform_le concreteHostWitness _ _ F.n (encodeCNF F).length T S _ _ hT hS
  have hSpace : HostRoundSpace.workspaceCells concreteHostWitness (encodeCNF F).length S ≤
      concreteCompiledSpaceBound F :=
    HostRoundSpace.workspaceCells_uniform_le concreteHostWitness _ _ F.n (encodeCNF F).length S _ hS
  rw [← concreteHost_program_eq]
  refine ⟨t,ht.trans hTime,?_,?_⟩
  · simpa only [GIR.Complexity.ContractAnswer.answer_eq] using hRun
  · intro j c hj hc
    exact (hPrefix j c hj hc).trans hSpace

#print axioms concreteCompiledSpaceExponent_sublinear
#print axioms executableMachine_concrete_resources

#print axioms executableMachine_concrete_time
#print axioms concreteCompiledTimeExponent_sublinear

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
