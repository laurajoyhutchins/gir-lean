import GIR.Complexity.Machine.CoordinateVectorLoop

/-! P08: close the physical orientation boundary. Remove the two input
terminators, consumeTerminators an empty output record list by actual instructions,
and reuse the existing stable record-order reversal. -/
namespace GIR.Complexity.CoordinateVectorOutput
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open CoordinatePairWriter (Data Code writerRegs writerRegs_inj)
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

def ports : Fin 4 → Fin 13 := ![12,3,0,10]
theorem ports_inj : Function.Injective ports := by decide

def restore : Code := liftCommand reverseRecordsCmd 0 2 writerRegs ports

theorem restore_eval (d : Data) (records : List (List Bool))
    (h12 : d.stacks 12 = encodeRecords records.reverse)
    (h0 : d.stacks 0 = encodeRecords []) (h10 : d.stacks 10 = []) :
    ∃ t : Nat, ∃ e : Data, Eval restore t d e ∧
      t ≤ 4+11*(records.map List.length).sum+19*records.length ∧
      e.stacks = Function.update (Function.update d.stacks 12 []) 0 (encodeRecords records) := by
  let a := filterState (d.regs 14) (d.regs 15) (d.regs 13)
    (encodeRecords records.reverse) (d.stacks 3) (encodeRecords []) []
  have hp : projectState writerRegs ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i
      · exact h12
      · rfl
      · exact h0
      · exact h10
  obtain ⟨t,ht,he⟩ := reverseRecords_eval records.reverse [] [] (d.stacks 3)
    (d.regs 14) (d.regs 15) (d.regs 13)
  rw [reverseRecords_budget,List.map_reverse,List.sum_reverse,List.length_reverse] at ht
  let b := filterState false true false [] (d.stacks 3) (encodeRecords records) []
  have hh : Eval reverseRecordsCmd t a b := by
    simpa [a,b] using he
  rw [← hp] at hh
  let e := embedState writerRegs ports d b
  have hrun := eval_liftCommand_from_state reverseRecordsCmd 0 2
    writerRegs ports d writerRegs_inj ports_inj hh
  refine ⟨t+1,e,hrun,by omega,?_⟩
  funext i
  by_cases hi : ∃ j : Fin 4, ports j = i
  · obtain ⟨j,rfl⟩ := hi
    have h := embedState_stack writerRegs ports d b ports_inj j
    fin_cases j <;> simpa [e,b,ports,filterState,h10] using h
  · rw [show e.stacks i = d.stacks i from embedState_stack_frame writerRegs ports d b i hi]
    have h12' : i ≠ 12 := by intro h; exact hi ⟨0,h.symm⟩
    have h0' : i ≠ 0 := by intro h; exact hi ⟨2,h.symm⟩
    simp [h12',h0']

def consumeTerminators : Code := .seq (RecordPrograms.atom (.pop 8 14 15))
  (.seq (RecordPrograms.atom (.pop 9 14 15))
    (.seq (RecordPrograms.atom (.set 14 false)) (RecordPrograms.atom (.push 0 14))))

/-- Consume exactly two terminators and physically push the initial
output terminator. The unread suffixes are not discarded. -/
theorem consumeTerminators_eval (d : Data) (leftSuffix rightSuffix : List Bool)
    (h8 : d.stacks 8 = false::leftSuffix)
    (h9 : d.stacks 9 = false::rightSuffix) (h0 : d.stacks 0 = []) :
    ∃ e : Data, Eval consumeTerminators 4 d e ∧
      e.stacks = Function.update
        (Function.update (Function.update d.stacks 8 leftSuffix) 9 rightSuffix) 0
        (encodeRecords []) := by
  let a := (StructuredProgram.Atom.pop (8 : Fin 13) (14 : Fin 16) 15).eval d
  let b := (StructuredProgram.Atom.pop (9 : Fin 13) (14 : Fin 16) 15).eval a
  let c := (StructuredProgram.Atom.set (14 : Fin 16) false).eval b
  let e := (StructuredProgram.Atom.push (0 : Fin 13) (14 : Fin 16)).eval c
  have he : Eval consumeTerminators 4 d e :=
    (Eval.base (StructuredProgram.Eval.atom _ d)).seq
      ((Eval.base (StructuredProgram.Eval.atom _ a)).seq
        ((Eval.base (StructuredProgram.Eval.atom _ b)).seq
          (Eval.base (StructuredProgram.Eval.atom _ c))))
  refine ⟨e,he,?_⟩
  funext i
  fin_cases i <;> simp [e,c,b,a,StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,
    h8,h9,h0,encodeRecords,Encoding.encodeList]

def finish : Code := .seq consumeTerminators restore

theorem finish_eval (d : Data) (records : List (List Bool))
    (leftSuffix rightSuffix : List Bool)
    (h8 : d.stacks 8 = false::leftSuffix)
    (h9 : d.stacks 9 = false::rightSuffix)
    (h12 : d.stacks 12 = encodeRecords records.reverse)
    (h0 : d.stacks 0 = []) (h10 : d.stacks 10 = []) :
    ∃ t : Nat, ∃ e : Data, Eval finish t d e ∧
      t ≤ 8+11*(records.map List.length).sum+19*records.length ∧
      e.stacks 0 = encodeRecords records ∧ e.stacks 12 = [] ∧
      e.stacks 8 = leftSuffix ∧ e.stacks 9 = rightSuffix ∧
      (∀ i : Fin 13, i ≠ 0 → i ≠ 8 → i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) := by
  obtain ⟨a,ha,has⟩ := consumeTerminators_eval d leftSuffix rightSuffix h8 h9 h0
  have ha12 : a.stacks 12 = encodeRecords records.reverse := by simp [has,h12]
  have ha0 : a.stacks 0 = encodeRecords [] := by simp [has]
  have ha10 : a.stacks 10 = [] := by simp [has,h10]
  obtain ⟨t,e,he,ht,hs⟩ := restore_eval a records ha12 ha0 ha10
  refine ⟨4+t,e,ha.seq he,by omega,?_,?_,?_,?_,?_⟩
  · simp [hs]
  · simp [hs]
  · simp [hs,has]
  · simp [hs,has]
  · intro i hi0 hi8 hi9 hi12
    simp [hs,has,hi0,hi8,hi9,hi12]

def command : Code := .seq CoordinateVectorLoop.command finish

/-- Complete physical vector addition with exact forward key encoding.
The caller supplies canonical equally wide keys and an empty accumulator
record. There is no semantic zip or serialization call in the code. -/
theorem command_eval (xs ys : List Nat) (hlen : xs.length = ys.length)
    (d : Data) (leftSuffix rightSuffix : List Bool)
    (hl : d.stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix)
    (hr : d.stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix)
    (ha : d.stacks 12 = encodeRecords []) (hw : CoordinateVectorLoop.ready d) :
    ∃ t : Nat, ∃ e : Data, Eval command t d e ∧
      t ≤ CoordinateVectorLoop.budget xs ys+9+
        11*(((List.zipWith (·+·) xs ys).map binaryNat).map List.length).sum+
        19*((List.zipWith (·+·) xs ys).map binaryNat).length ∧
      e.stacks 0 = InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys) ∧
      e.stacks 8 = leftSuffix ∧ e.stacks 9 = rightSuffix ∧ e.stacks 12 = [] := by
  obtain ⟨t,a,ht,htb,ha8,ha9,ha12,haw⟩ :=
    CoordinateVectorLoop.command_eval xs ys hlen d leftSuffix rightSuffix [] hl hr ha hw
  let records := (List.zipWith (·+·) xs ys).map binaryNat
  have hrev : a.stacks 12 = encodeRecords records.reverse := by
    simpa [records] using ha12
  obtain ⟨u,e,he,hub,he0,he12,he8,he9,_⟩ :=
    finish_eval a records leftSuffix rightSuffix ha8 ha9 hrev (haw.1 0) haw.2.1
  refine ⟨t+u,e,ht.seq he,?_,he0,he8,he9,he12⟩
  dsimp [records] at hub
  omega

#print axioms restore_eval
#print axioms consumeTerminators_eval
#print axioms finish_eval
#print axioms command_eval
end GIR.Complexity.CoordinateVectorOutput
