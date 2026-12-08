import GIR.Complexity.OccurrenceProducer
import GIR.Complexity.OccurrenceGroupProducer

/-! Actual fixed instruction table for the occurrence-reduction producer.
All source parsing, copies, group scans, cycle-row writing, marker emission,
and order restoration are machine commands. The full end-to-end resource
and refinement theorem is a separate obligation; the smoke runner is not
used by this command. -/
namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines

abbrev Data := StructuredProgram.State 12 32
abbrev Code := Cmd 12 32

private def atom (a : StructuredProgram.Atom 12 32) : Code := .base (.atom a)
private def sequence : List Code → Code
  | [] => .base .skip
  | c::cs => .seq c (sequence cs)

private def clear (port : Fin 32) : Code := .call (clearProgram port 0 1)
private def copy (src dst tmp : Fin 32) : Code := .call (copyProgram src dst tmp 0 1)
private def move (src dst : Fin 32) : Code := .call (transferProgram src dst 0 1)
private def seed (port : Fin 32) : Code :=
  sequence [atom (.set 0 false), atom (.push port 0)]
private def mark (port : Fin 32) : Code :=
  sequence [atom (.set 0 true), atom (.push port 0)]

private def regs (r : Nat) (h : r ≤ 12) : Fin r ↪ Fin 12 := Fin.castLEEmb h
private def rowPorts : Fin 10 ↪ Fin 32 := Fin.castLEEmb (by decide)
private def groupPorts : Fin 8 ↪ Fin 32 where
  toFun := ![13,14,15,16,17,18,19,20]
  inj' := by decide

private def originalsReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![6,2,10,4]
  inj' := by decide
private def groupReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![19,2,21,17]
  inj' := by decide
private def rowsReversePorts : Fin 4 ↪ Fin 32 where
  toFun := ![9,2,31,17]
  inj' := by decide

private def reverseRecordsAt (ports : Fin 4 ↪ Fin 32) : Code :=
  .call (ProgramLinking.liftProgram SubexpNormalizeProgram.reverseRecordsProgram
    (regs 3 (by decide)) ports)

private def rowProducer : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceProducer.visitFormula 7 9)
    (regs 3 (by decide)) rowPorts)
private def groupProducer : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceGroupProducer.scan 0 6)
    (regs 8 (by decide)) groupPorts)

/-- Input group record is a negative literal code. Restore its orientation
onto the designated empty stack, using the parser's reversed payload. -/
private def groupFieldPorts : Fin 2 ↪ Fin 32 where
  toFun := ![21,23]
  inj' := by decide
private def readGroupField (dst : Fin 32) : Code :=
  sequence [.call (ProgramLinking.liftProgram ParserProgram.frameProgram
    (regs 2 (by decide)) groupFieldPorts), move 23 dst]

private def literalRowPorts : Fin 4 ↪ Fin 32 where
  toFun := ![27,30,28,29]
  inj' := by decide
private def rowRecordPorts : Fin 4 ↪ Fin 32 where
  toFun := ![28,30,9,29]
  inj' := by decide
private def emitAt (ports : Fin 4 ↪ Fin 32) : Code :=
  .call (ProgramLinking.liftProgram (compiled OccurrenceProducer.emitWord 0 2)
    (regs 3 (by decide)) ports)

/-- Emit one implication (left false, right true). Both input words are
negative-code unary fields; pushing one true bit changes only the
right polarity. The two literal records are prepended in reverse
construction order so the completed row has the required order. -/
def emitEdge (left right : Fin 32) : Code :=
  sequence [seed 28, copy right 27 29, mark 27, emitAt literalRowPorts,
    copy left 27 29, emitAt literalRowPorts, emitAt rowRecordPorts]

private def nextGroupTag : Code := atom (.pop 21 10 1)
private def cycleBody : Code :=
  sequence [readGroupField 26, emitEdge 25 26,
    clear 25, copy 26 25 29, clear 26, atom (.set 11 true), nextGroupTag]

/-- The first selected occurrence contributes one used-variable mark.
A singleton emits no implication. Subsequent occurrences emit path
edges; only a non-singleton emits the closing edge back to the first.
The group list is forward-ordered before this service begins. -/
def emitGroup : Code :=
  sequence [atom (.set 11 false), nextGroupTag,
    .ite 10
      (sequence [mark 22, readGroupField 24, copy 24 25 29,
        nextGroupTag, .while 10 cycleBody,
        .ite 11 (emitEdge 25 24) (.base .skip), clear 24, clear 25])
      (.base .skip)]

private def nextVariableTag : Code := atom (.pop 11 8 9)

/-- Each variable query is generated from the previous one on stack 12.
The original-ID list on stack 10 is copied and scanned afresh. No
group, advice, graph, or used-variable marker is supplied by a caller. -/
def visitVariable : Code :=
  sequence [copy 10 13 17, copy 12 17 29, move 17 15,
    seed 18, seed 19, groupProducer, clear 15, clear 18,
    seed 21, reverseRecordsAt groupReversePorts, emitGroup,
    mark 12, nextVariableTag]

/-- Raw input: stack 7 contains the existing nested raw CNF body word,
stack 11 contains a copy of the original unary ambient dimension, all
other stacks empty. Output: stack 31 contains the numbered original rows
and implication cycles, stack 22 the terminated unary used-marker word,
stack 2 twice the occurrence count in unary, and stack 10 the original IDs
in source order. No data-dependent code generation occurs. -/
def command : Code :=
  sequence [seed 5, seed 6, seed 9, rowProducer,
    seed 10, reverseRecordsAt originalsReversePorts,
    seed 12, seed 22, nextVariableTag, .while 8 visitVariable,
    seed 31, reverseRecordsAt rowsReversePorts, clear 5, clear 12]

def program := compiled command 7 31

def inputState (n : Nat) (body : List Bool) : Data :=
  ⟨fun _ => false, fun i => if i = 7 then body else
    if i = 11 then Encoding.encodeNat n else []⟩

/-- Bounded diagnostic replay of the actual compiled instruction table.
Fuel is only a test harness input, never an instruction or runtime oracle
of the producer. -/
def replay (fuel : Nat) (c : Cfg 12 32 (size command+1)) :
    Option (Cfg 12 32 (size command+1)) :=
  if c.pc.isNone then some c else
    match fuel with
    | 0 => none
    | k+1 => (step program c).bind (replay k)

def runFixture (fuel n : Nat) (rows : List (List Nat)) :
    Option (List Bool × List Bool × List Bool × List Bool) := do
  let body := Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) rows
  let e ← replay fuel ((inputState n body).withPC (some program.entry))
  pure (e.stacks 31,e.stacks 22,e.stacks 2,e.stacks 10)

end GIR.Complexity.OccurrenceReductionMachine
