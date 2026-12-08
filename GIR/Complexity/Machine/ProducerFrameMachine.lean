import GIR.Complexity.Representation.BatchRecordModel
import GIR.Complexity.Representation.ProducerFramingBudget
import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram

/-! Fixed producer-side framing adapters. Reuse the existing frame writer
and stable record-order reversal, not a new serializer. Input words are
already reversed on the designated scratch stack; their computation,
reversal and transfer into these ports must be charged by the caller.
-/
namespace GIR.Complexity.ProducerFrameMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpNormalizeProgram (filterState emitRecordProgram emitRecord_trace
  reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
open ProducerFramingBudget
open ContractionBatch (Batch)

abbrev Data := StructuredProgram.State 3 4
abbrev Code := Cmd 3 4

/-- Stack 3 contains the reversed payload, stack 2 the record-list
accumulator. Stacks 0 and 1 and register 2 are preserved. -/
def recordCons : Code := .call emitRecordProgram

theorem recordCons_eval (bits source work output : List Bool) (v p flag : Bool) :
    Eval recordCons (recordWriteSteps bits)
      (filterState v p flag source work output bits.reverse)
      (filterState true false flag source work
        (true :: (Encoding.frame bits ++ output)) []) :=
  .call _ (emitRecord_trace bits source work output v p flag)

/-- Remove the list-cons tag when writing a standalone escaped field.
The remaining escape frame is unchanged, including its terminator. -/
def popTag : Code := .base (.atom (.pop 2 0 1))

theorem popTag_eval (source work output : List Bool) (flag : Bool) :
    Eval popTag 1
      (filterState true false flag source work (true::output) [])
      (filterState true true flag source work output []) := by
  apply Eval.base
  simpa [popTag,filterState,StructuredProgram.Atom.eval,
    StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,
    execInstr,readRegs] using
    StructuredProgram.Eval.atom
      (StructuredProgram.Atom.pop (2 : Fin 4) (0 : Fin 3) 1)
      (filterState true false flag source work (true::output) [])

def frameOnto : Code := .seq recordCons popTag

theorem frameOnto_eval (bits source work output : List Bool) (v p flag : Bool) :
    Eval frameOnto (5*bits.length+8)
      (filterState v p flag source work output bits.reverse)
      (filterState true true flag source work
        (Encoding.frame bits ++ output) []) := by
  exact (recordCons_eval bits source work output v p flag).seq
    (popTag_eval source work _ flag)

def pushSign : Code := .base (.atom (.push 2 2))

theorem pushSign_eval (source work output : List Bool) (flag : Bool) :
    Eval pushSign 1
      (filterState true true flag source work output [])
      (filterState true true flag source work (flag::output) []) := by
  apply Eval.base
  simpa [pushSign,filterState,StructuredProgram.Atom.eval,
    StructuredProgram.State.ofCfg,StructuredProgram.Atom.instr,
    execInstr] using
    StructuredProgram.Eval.atom
      (StructuredProgram.Atom.push (2 : Fin 4) (2 : Fin 3))
      (filterState true true flag source work output [])

/-- Prefix the magnitude frame and sign to the already constructed
coordinate-list encoding, yielding the exact existing TermWords payload. -/
def termHeader : Code := .seq frameOnto pushSign

theorem termHeader_eval (w : TermWords) (source work : List Bool) (v p : Bool) :
    Eval termHeader (5*w.magnitude.length+9)
      (filterState v p w.negative source work
        (ProgramEncoding.encodeRecords w.coordinates) w.magnitude.reverse)
      (filterState true true w.negative source work w.payload []) := by
  exact (frameOnto_eval w.magnitude source work
    (ProgramEncoding.encodeRecords w.coordinates) v p w.negative).seq
    (pushSign_eval source work _ w.negative)

/-- Prefix the unary axis frame to the already constructed term-list
encoding. Axis word production is not performed by this adapter. -/
theorem batchHeader_eval (b : Batch) (source work : List Bool) (v p flag : Bool) :
    Eval frameOnto (5*b.axisWord.length+8)
      (filterState v p flag source work
        (ProgramEncoding.encodeRecords (b.terms.map TermWords.payload)) b.axisWord.reverse)
      (filterState true true flag source work b.payload []) :=
  frameOnto_eval b.axisWord source work _ v p flag

/-- This is the exact record writer for the existing stream format.
Prepending in visitation order produces a reversed record list. -/
theorem batchCons_eval (b : Batch) (acc : List (List Bool))
    (source work : List Bool) (v p flag : Bool) :
    Eval recordCons (recordWriteSteps b.payload)
      (filterState v p flag source work (ProgramEncoding.encodeRecords acc) b.payload.reverse)
      (filterState true false flag source work
        (ProgramEncoding.encodeRecords (b.payload::acc)) []) :=
  recordCons_eval b.payload source work _ v p flag

/-- Recover forward order from the physical reversed accumulator;
the already qualified source-level traversal projection can use this
exact same order. The target stack must be initialized with its terminator. -/
theorem restoreBatchOrder_eval (bs : List Batch) (suffix work : List Bool)
    (v p flag : Bool) :
    ∃ steps ≤ 10*(ProgramEncoding.encodeRecords (bs.map Batch.payload)).length,
      Eval reverseRecordsCmd steps
        (filterState v p flag
          (ProgramEncoding.encodeRecords ((bs.map Batch.payload).reverse) ++ suffix)
          work (ProgramEncoding.encodeRecords []) [])
        (filterState false true false suffix work
          (ProgramEncoding.encodeRecords (bs.map Batch.payload)) []) := by
  let records := bs.map Batch.payload
  obtain ⟨n, hn, he⟩ := reverseRecords_eval records.reverse [] suffix work v p flag
  refine ⟨n, ?_, ?_⟩
  · rw [reverseRecords_budget] at hn
    have hl := ProgramEncoding.encodeRecords_length records
    simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hn
    change n ≤ 10*(ProgramEncoding.encodeRecords records).length
    omega
  · simpa [records] using he

def termHeaderProgram := compiled termHeader 3 2
def frameOntoProgram := compiled frameOnto 3 2

/-- Actual primitive-machine execution, not a charge on an arbitrary
semantic function. The cost is linear in the supplied magnitude width. -/
theorem termHeader_primitive (w : TermWords) (source work : List Bool) (v p : Bool) :
    Computation.RunsIn (primitive termHeaderProgram).step
      (primitiveOverhead termHeaderProgram * (5*w.magnitude.length+10))
      (primitiveCfg termHeaderProgram
        ((filterState v p w.negative source work
          (ProgramEncoding.encodeRecords w.coordinates) w.magnitude.reverse).withPC
          (some termHeaderProgram.entry)))
      (primitiveCfg termHeaderProgram
        ((filterState true true w.negative source work w.payload []).withPC none)) := by
  exact primitive_execution (termHeader_eval w source work v p) 3 2

#print axioms recordCons_eval
#print axioms popTag_eval
#print axioms frameOnto_eval
#print axioms pushSign_eval
#print axioms termHeader_eval
#print axioms batchHeader_eval
#print axioms batchCons_eval
#print axioms restoreBatchOrder_eval
#print axioms termHeader_primitive
end GIR.Complexity.ProducerFrameMachine
