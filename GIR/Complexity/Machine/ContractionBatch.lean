import GIR.Complexity.Representation.BatchRecordModel
import GIR.Complexity.Machine.PolynomialMachine

/-! Runtime axis word followed by the complete framed polynomial. The
signed totals survive across batches; batch generation is separate. -/
namespace GIR.Complexity.ContractionBatch
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open TermHeaderMachine (Data Code)
open TermContributionMachine (totals)
open PolynomialMachine (mass remainingMass canonical)

def ports : RecordPrograms.Ports 16 12 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 6
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def ready (cap : List Bool) (d : Data) : Prop :=
  d.stacks 5 = cap ∧ canonical d ∧
  (∀ i : Fin 12, i ∈ ([1,2,3,4,6,9,10,11] : List (Fin 12)) → d.stacks i = [])

def clearAxis : Code := .call (StackRoutines.clearProgram 6 0 1)
def command : Code := .seq (RecordPrograms.reader ports) (.seq PolynomialMachine.command clearAxis)
/-- Nested batch space is the maximum of the axis-reader footprint and
the inner polynomial peak plus its local axis cleanup allowance. -/
def peakBudget (cap : List Bool) (K : Nat) (b : Batch) (d : Data) : Nat :=
  max (stackBits d.stacks+(6*b.axisWord.length+4))
    (PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3))

theorem command_peak_eval (cap : List Bool) (K : Nat) (b : Batch) (d : Data)
    (hr : ready cap d) (hp : d.stacks 0 = b.payload)
    (hm : mass (totals d)+b.mass ≤ 2^K) :
    ∃ t e, ProducerControl.PeakEval (peakBudget cap K b d) command t d e ∧ t ≤ budget cap K b ∧ ready cap e ∧
      e.stacks 0 = [] ∧ mass (totals e) ≤ mass (totals d)+b.mass ∧
      (totals e).value = (totals d).value+b.value (toNat cap) := by
  let stream := encodeRecords (b.terms.map TermWords.payload)
  let a := RecordPrograms.state ports d false true (d.regs 2) stream b.axisWord.reverse
  have hself : RecordPrograms.state ports d (d.regs 0) (d.regs 1) (d.regs 2)
      (Encoding.frame b.axisWord ++ stream) [] = d := by
    apply RecordPrograms.state_eq_self <;> first | rfl | exact hp | exact hr.2.2 6 (by decide)
  have ha := RecordPrograms.reader_eval ports d b.axisWord stream [] (d.regs 0) (d.regs 1) (d.regs 2)
  rw [hself,List.append_nil] at ha
  have ha5 : a.stacks 5 = cap := by simpa [a,ports,RecordPrograms.state] using hr.1
  have ha6 : (a.stacks 6).length = b.axis+1 := by simp [a,ports,RecordPrograms.state,Batch.axisWord]
  have ha0 : a.stacks 0 = stream := by simp [a,ports,RecordPrograms.state]
  have ha7 : a.stacks 7 = d.stacks 7 := by simp [a,ports,RecordPrograms.state]
  have ha8 : a.stacks 8 = d.stacks 8 := by simp [a,ports,RecordPrograms.state]
  have haTot : totals a = totals d := by
    simp [totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,GeographicAccumulator.totals,Function.comp_def,ha7,ha8]
  have haReady : TermMachine.ready cap b.axis a := by
    refine ⟨ha5,ha6,?_⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [a,ports,RecordPrograms.state] using hr.2.2 _ (by decide)
  have haBound : PolynomialMachine.bounded cap b.axis K b.terms a :=
    ⟨haReady,PolynomialMachine.canonical_frame d a ha7 ha8 hr.2.1,by rw [haTot]; exact hm⟩
  have ha1 : a.stacks 1 = [] := by simpa [a,ports,RecordPrograms.state] using hr.2.2 1 (by decide)
  have hs : RecordPrograms.state PolynomialMachine.ports a (a.regs 13) (a.regs 14) (a.regs 15) (stream++[]) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · change a.stacks 0 = stream++[]; simpa using ha0
    · exact ha1
  obtain ⟨u,next,hu,hnext,hval,hp⟩ := PolynomialMachine.command_peak_eval cap b.axis K b.terms a haBound [] (a.regs 13) (a.regs 14) (a.regs 15)
  rw [hs] at hp
  let c := RecordPrograms.state PolynomialMachine.ports next false true false [] []
  have hcBound := PolynomialMachine.state_bounded cap b.axis K [] next hnext false true false [] []
  have hcTot : totals c = ownedScanFold (toNat cap) b.axis (b.terms.map TermWords.term) (totals d) := by
    rw [show totals c = totals next from PolynomialMachine.state_totals _ _ _ _ _ _,hval,haTot]
  let e : Data := ⟨readRegs c.regs 0 1 none,StackRoutines.clearStacks 6 c.stacks⟩
  have he : Eval clearAxis (2*(b.axis+1)+3) c e := by
    have h := ListRegisterProgram.clear_run (r := 16) (s := 12) 6 0 1 c.regs c.stacks
    rw [hcBound.1.2.1] at h
    exact .call _ h
  have he7 : e.stacks 7 = c.stacks 7 := by simp [e,StackRoutines.clearStacks]
  have he8 : e.stacks 8 = c.stacks 8 := by simp [e,StackRoutines.clearStacks]
  have heTot : totals e = totals c := by
    simp [totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,GeographicAccumulator.totals,Function.comp_def,he7,he8]
  have hcReady := hcBound.1
  have hread := ProducerControl.PeakEval.of_eval ha
    (S := stackBits d.stacks+(6*b.axisWord.length+4)) (by omega)
  have hclearStart : stackBits c.stacks ≤ PolynomialMachine.peakBudget cap b.axis K b.terms [] := by
    obtain ⟨_,hspace⟩ := hp.compiled_halt 0 7
    have hh := hspace (u+1) (c.withPC none) le_rfl (compiled_halt_trace hp.1 0 7)
    exact hh
  have hclear := ProducerControl.PeakEval.of_eval he
    (S := PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3)) (by omega)
  have hpoly := hp.mono (show PolynomialMachine.peakBudget cap b.axis K b.terms [] ≤
      PolynomialMachine.peakBudget cap b.axis K b.terms []+(2*(b.axis+1)+3) by omega)
  refine ⟨_,e,hread.seq_max (hpoly.seq hclear),?_,?_,?_,?_,?_⟩
  · unfold budget Batch.axisWord at *
    simp only [List.length_replicate]
    omega
  · refine ⟨?_,PolynomialMachine.canonical_frame c e he7 he8 hcBound.2.1,?_⟩
    · simpa [e,StackRoutines.clearStacks] using hcReady.1
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [e,c,StackRoutines.clearStacks,PolynomialMachine.ports,RecordPrograms.state]
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 2 (by decide)
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 3 (by decide)
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 4 (by decide)
      · simp [e,StackRoutines.clearStacks]
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 9 (by decide)
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 10 (by decide)
      · simpa [e,StackRoutines.clearStacks] using hcReady.2.2 11 (by decide)
  · simp [e,c,StackRoutines.clearStacks,PolynomialMachine.ports,RecordPrograms.state]
  · rw [heTot,hcTot]
    simpa [mass,Batch.mass,remainingMass,List.map_map,Function.comp_def] using
      ownedScanFold_mass (toNat cap) b.axis (b.terms.map TermWords.term) (totals d)
  · rw [heTot,hcTot,ownedScanFold_value]
    rfl

theorem command_eval (cap : List Bool) (K : Nat) (b : Batch) (d : Data)
    (hr : ready cap d) (hp : d.stacks 0 = b.payload)
    (hm : mass (totals d)+b.mass ≤ 2^K) :
    ∃ t e, Eval command t d e ∧ t ≤ budget cap K b ∧ ready cap e ∧
      e.stacks 0 = [] ∧ mass (totals e) ≤ mass (totals d)+b.mass ∧
      (totals e).value = (totals d).value+b.value (toNat cap) := by
  obtain ⟨t,e,he,ht,hr',h0,hmass,hval⟩ := command_peak_eval cap K b d hr hp hm
  exact ⟨t,e,he.1,ht,hr',h0,hmass,hval⟩

def program := compiled command 0 7

/-- The bounded physical batch trace survives compilation and the halt
instruction, and can be lifted into the outer stream with a frame. -/
theorem program_peak_execution (cap : List Bool) (K : Nat) (b : Batch) (d : Data)
    (hr : ready cap d) (hp : d.stacks 0 = b.payload)
    (hm : mass (totals d)+b.mass ≤ 2^K) :
    ∃ t e, ProducerControl.SpaceTrace program (peakBudget cap K b d) t
        (d.withPC (some program.entry)) (e.withPC none) ∧
      Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ budget cap K b+1 ∧ ready cap e ∧ e.stacks 0 = [] ∧
      mass (totals e) ≤ mass (totals d)+b.mass ∧
      (totals e).value = (totals d).value+b.value (toNat cap) := by
  obtain ⟨t,e,he,ht,hready,h0,hmass,hval⟩ := command_peak_eval cap K b d hr hp hm
  exact ⟨t+1,e,he.compiled_space 0 7,compiled_halt_trace he.1 0 7,
    by omega,hready,h0,hmass,hval⟩

theorem program_execution (cap : List Bool) (K : Nat) (b : Batch) (d : Data)
    (hr : ready cap d) (hp : d.stacks 0 = b.payload)
    (hm : mass (totals d)+b.mass ≤ 2^K) :
    ∃ t e, Trace program t (d.withPC (some program.entry)) (e.withPC none) ∧
      t ≤ budget cap K b+1 ∧ ready cap e ∧ e.stacks 0 = [] ∧
      mass (totals e) ≤ mass (totals d)+b.mass ∧
      (totals e).value = (totals d).value+b.value (toNat cap) := by
  obtain ⟨t,e,_,ht,hn,hready,h0,hmass,hval⟩ := program_peak_execution cap K b d hr hp hm
  exact ⟨t,e,ht,hn,hready,h0,hmass,hval⟩

#print axioms command_eval
#print axioms command_peak_eval
#print axioms program_peak_execution
#print axioms program_execution
end GIR.Complexity.ContractionBatch
