import GIR.Complexity.Machine.ProducerAdviceArchive
import GIR.Complexity.Machine.ProducerLayout
import GIR.Complexity.Machine.ProducerControllerAdmission
import GIR.Complexity.Machine.ProducerClusterWidth
import GIR.Complexity.Machine.ProducerDigitQuery
import GIR.Complexity.Machine.ProducerIndexedRecord
import GIR.Complexity.Machine.ProducerCoordinateColumn
import GIR.Complexity.Machine.ProducerClusterAdmission
import GIR.Complexity.Machine.ProducerAssignmentGuard
import GIR.Complexity.Machine.ProducerAssignmentGuardExecution
import GIR.Complexity.Machine.ProducerLocalCheckResources

/-! Diagnostic fixtures run the actual compiled fixed instruction table.
Fuel is only a test termination guard; it is not a machine cost theorem. -/
namespace GIR.Complexity.ProducerControl.Fixtures
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls
open GIR.Counting GIR.RobustRetrieval

/-- Execute the same Boolean checks through the executable evaluator;
report each case and reject any false result. -/
private def requireFixture (name : String) (check : Unit → Bool) : IO Unit := do
  IO.println s!"Producer fixture {name}: start"
  unless check () do
    throw (IO.userError s!"Producer fixture {name}: failed")
  IO.println s!"Producer fixture {name}: passed"

def ports : Ports 4 5 := ⟨0,1,2,3,0,1,2⟩

/-- Copy the live reversed path to a framed output record and restore it
with real pops and pushes. No semantic callback is used in these tests. -/
def collect : Cmd 4 5 :=
  seqs [atom (.set 0 false), atom (.push 4 0),
    atom (.pop 2 0 1),
    .while 1 (seqs [atom (.push 3 0), atom (.pop 2 0 1)]),
    atom (.pop 3 0 1),
    .while 1 (seqs [atom (.push 2 0), atom (.push 4 0),
      atom (.set 0 true), atom (.push 4 0), atom (.pop 3 0 1)])]

def framePath (w : List Bool) : List Bool :=
  w.flatMap (fun b => [true,b]) ++ [false]

def expected (ws : List (List Bool)) : List Bool :=
  ws.reverse.flatMap framePath

def runFor {r s l : Nat} (p : BitProgram.Program r s l) :
    Nat → BitProgram.Cfg r s l → BitProgram.Cfg r s l
  | 0,c => c
  | n+1,c => match BitProgram.step p c with
    | none => c
    | some next => runFor p n next

def check (cmd : Cmd 4 5) (a b out : List Bool) (fuel : Nat) : Bool :=
  let p := compiled cmd 0 4
  let c : BitProgram.Cfg 4 5 _ := ⟨some p.entry, fun _ => false,
    fun i => if i = 0 then a else if i = 1 then b else []⟩
  let f := runFor p fuel c
  f.pc.isNone && !f.regs 3 &&
    f.stacks 0 == a && f.stacks 1 == b &&
    f.stacks 2 == [] && f.stacks 3 == [] && f.stacks 4 == out

def maskCheck (n cap : Nat) : Bool :=
  check (masks ports collect) (List.replicate n true) (List.replicate cap true)
    (expected ((boundedWeightMasks n cap).map List.reverse)) 10000

def choiceCheck (ds : List Nat) : Bool :=
  let ws := foldChoices (fun w acc => radixWords w.reverse :: acc)
    (ds.map List.range) [] []
  check (choices ports collect) (radixWords ds) []
    (ws.flatMap framePath) 10000

#eval requireFixture "1: maskCheck" (fun _ => (maskCheck 0 0))
#eval requireFixture "2: maskCheck" (fun _ => (maskCheck 0 3))
#eval requireFixture "3: maskCheck" (fun _ => (maskCheck 5 0))
#eval requireFixture "4: maskCheck" (fun _ => (maskCheck 5 2))
#eval requireFixture "5: maskCheck" (fun _ => (maskCheck 4 7))
#eval requireFixture "6: maskCheck" (fun _ => (maskCheck 4 4))
#eval requireFixture "7: choiceCheck" (fun _ => (choiceCheck []))
#eval requireFixture "8: choiceCheck" (fun _ => (choiceCheck [0]))
#eval requireFixture "9: choiceCheck" (fun _ => (choiceCheck [2,0,3]))
#eval requireFixture "10: choiceCheck" (fun _ => (choiceCheck [1,1,1]))
#eval requireFixture "11: choiceCheck" (fun _ => (choiceCheck [2,3,2]))
#eval requireFixture "12: choiceCheck" (fun _ => (choiceCheck [3,1,2]))

/-- Exercise the real block scan and linked copy/clear programs, including
empty blocks and zero keys. Only the compact input is supplied. -/
def archiveCheck (ms : List Nat) (k : Nat) : Bool :=
  let p := compiled adviceArchive 3 2
  let c : BitProgram.Cfg 4 6 _ := ⟨some p.entry, fun i => i == 2 || i == 3,
    fun i => if i = 3 then radixWords ms.reverse else if i = 4 then List.replicate k true else []⟩
  let f := runFor p 20000 c
  f.pc.isNone && f.regs 2 && f.regs 3 &&
    f.stacks 0 == [] && f.stacks 1 == [] && f.stacks 2 == radixWords (expandedRadices ms k) &&
    f.stacks 3 == [] && f.stacks 4 == List.replicate k true && f.stacks 5 == []

#eval requireFixture "13: archiveCheck" (fun _ => (archiveCheck [] 0))
#eval requireFixture "14: archiveCheck" (fun _ => (archiveCheck [] 3))
#eval requireFixture "15: archiveCheck" (fun _ => (archiveCheck [0] 2))
#eval requireFixture "16: archiveCheck" (fun _ => (archiveCheck [2,0,3] 0))
#eval requireFixture "17: archiveCheck" (fun _ => (archiveCheck [2,0,3] 1))
#eval requireFixture "18: archiveCheck" (fun _ => (archiveCheck [3,1,4,0] 5))

/- Admission executes actual compiled copy commands; no preloaded
controller words are supplied. -/
def admissionCheck (cmd : Cmd 4 5) (source : List Bool)
    (expectedRemaining expectedBudget : List Bool) : Bool :=
  let p := compiled cmd 3 0
  let c : BitProgram.Cfg 4 5 _ := ⟨some p.entry, fun _ => false,
    fun i => if i = 3 then source else []⟩
  let f := runFor p 20000 c
  f.pc.isNone && f.stacks 0 == expectedRemaining &&
    f.stacks 1 == expectedBudget && f.stacks 2 == [] &&
    f.stacks 3 == source && f.stacks 4 == []

#eval requireFixture "19: admissionCheck" (fun _ => (admissionCheck (loadChoices ports 3 4) (radixWords [2,0,5])
  (radixWords [2,0,5]) []))
#eval requireFixture "20: admissionCheck" (fun _ => (admissionCheck (loadChoices ports 3 4) [] [] []))
#eval requireFixture "21: admissionCheck" (fun _ => (admissionCheck (loadSingleton ports 3 4) [] (radixWord 0) []))
#eval requireFixture "22: admissionCheck" (fun _ => (admissionCheck (loadSingleton ports 3 4) (List.replicate 7 true) (radixWord 7) []))
#eval requireFixture "23: admissionCheck" (fun _ => (admissionCheck (loadAssignments ports 3 4) [] [] []))
#eval requireFixture "24: admissionCheck" (fun _ => (admissionCheck (loadAssignments ports 3 4) (List.replicate 6 true)
  (List.replicate 6 true) (List.replicate 6 true)))

def clusterWidthCheck (labels : List Nat) (color : Nat) : Bool :=
  let binary := OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.binaryNat
  let p := compiled GIR.Complexity.ProducerClusterWidth.command 0 6
  let c : BitProgram.Cfg 7 7 _ := ⟨some p.entry,fun _ => false,
    fun i => if i = 0 then ProgramEncoding.encodeRecords (labels.map binary)
      else if i = 2 then (binary color).reverse else []⟩
  let f := runFor p 20000 c
  f.pc.isNone && f.stacks 0 == [] && f.stacks 1 == [] &&
    f.stacks 2 == (binary color).reverse && f.stacks 3 == [] && f.stacks 4 == [] &&
    f.stacks 5 == (labels.map (· == color)).reverse &&
    f.stacks 6 == List.replicate (labels.countP (· == color)) true

#eval requireFixture "25: clusterWidthCheck" (fun _ => (clusterWidthCheck [] 0))
#eval requireFixture "26: clusterWidthCheck" (fun _ => (clusterWidthCheck [0,1,2,0,3] 0))
#eval requireFixture "27: clusterWidthCheck" (fun _ => (clusterWidthCheck [7,7,0,2,7] 7))
#eval requireFixture "28: clusterWidthCheck" (fun _ => (clusterWidthCheck [0,1,2] 6))
#eval requireFixture "29: clusterWidthCheck" (fun _ => (clusterWidthCheck [3,3,3,3] 3))

def digitQueryCheck (n : Nat) : Bool :=
  let p := compiled GIR.Complexity.ProducerDigitQuery.command 0 0
  let c : BitProgram.Cfg 3 3 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then radixWord n else []⟩
  let f := runFor p 20000 c
  f.pc.isNone &&
    f.stacks 0 == (SqrtLogSpace.DisjointReuse.binaryNat n).reverse &&
    f.stacks 1 == [] && f.stacks 2 == []

#eval requireFixture "30: digitQueryCheck" (fun _ => (digitQueryCheck 0))
#eval requireFixture "31: digitQueryCheck" (fun _ => (digitQueryCheck 1))
#eval requireFixture "32: digitQueryCheck" (fun _ => (digitQueryCheck 2))
#eval requireFixture "33: digitQueryCheck" (fun _ => (digitQueryCheck 7))
#eval requireFixture "34: digitQueryCheck" (fun _ => (digitQueryCheck 16))

def indexedCheck (pre : List (List Bool)) (selected : List Bool)
    (rest : List (List Bool)) : Bool :=
  let p := compiled GIR.Complexity.ProducerIndexedRecord.command 0 1
  let c : BitProgram.Cfg 5 3 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then ProgramEncoding.encodeRecords (pre++selected::rest)
      else if i = 2 then radixWord pre.length else []⟩
  let f := runFor p 20000 c
  f.pc.isNone && f.stacks 0 == ProgramEncoding.encodeRecords rest &&
    f.stacks 1 == selected.reverse && f.stacks 2 == []

#eval requireFixture "35: indexedCheck" (fun _ => (indexedCheck [] [false,true] [[true]]))
#eval requireFixture "36: indexedCheck" (fun _ => (indexedCheck [[]] [] [[false,true]]))
#eval requireFixture "37: indexedCheck" (fun _ => (indexedCheck [[true,false],[],[true,true]] [false,false,true] []))
#eval requireFixture "38: indexedCheck" (fun _ => (indexedCheck [[false],[true,true]] [true,false] [[true],[]]))

def columnCheck (rows : List (List Nat)) (axis : Nat) : Bool :=
  let binary := SqrtLogSpace.DisjointReuse.binaryNat
  let p := compiled GIR.Complexity.ProducerCoordinateColumn.command 0 0
  let c : BitProgram.Cfg 8 8 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then ProgramEncoding.encodeRecords
      (rows.map fun row => ProgramEncoding.encodeRecords (row.map binary))
      else if i = 2 then radixWord axis
      else if i = 7 then ProgramEncoding.encodeRecords [] else []⟩
  let f := runFor p 30000 c
  f.pc.isNone && f.stacks 0 == ProgramEncoding.encodeRecords
    (rows.map fun row => binary (row[axis]!)) &&
    f.stacks 1 == [] && f.stacks 2 == radixWord axis &&
    f.stacks 3 == [] && f.stacks 4 == [] && f.stacks 5 == [] &&
    f.stacks 6 == [] && f.stacks 7 == []

#eval requireFixture "39: columnCheck" (fun _ => (columnCheck [] 0))
#eval requireFixture "40: columnCheck" (fun _ => (columnCheck [[1,2],[4,8],[0,3]] 0))
#eval requireFixture "41: columnCheck" (fun _ => (columnCheck [[1,2],[4,8],[0,3]] 1))
#eval requireFixture "42: columnCheck" (fun _ => (columnCheck [[9,0,4],[1,1,1],[7,6,2]] 2))

/-- The only new diagnostic boundary is the integrated service:
address archive + copied live digits + previous assignment counters. -/
def clusterAdmissionCheck (rows : List (List Nat)) (axis color old : Nat) : Bool :=
  let binary := SqrtLogSpace.DisjointReuse.binaryNat
  let p := compiled GIR.Complexity.ProducerClusterAdmission.command 0 11
  let c : BitProgram.Cfg 12 16 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then ProgramEncoding.encodeRecords
      (rows.map fun row => ProgramEncoding.encodeRecords (row.map binary))
      else if i = 2 then radixWord axis
      else if i = 7 then ProgramEncoding.encodeRecords []
      else if i = 8 then radixWord color
      else if i = 13 || i = 14 then List.replicate old true else []⟩
  let f := runFor p 50000 c
  let mask := rows.map fun row => row[axis]! == color
  let w := List.replicate (mask.countP id) true
  f.pc.isNone && f.stacks 10 == mask.reverse && f.stacks 11 == w &&
    f.stacks 13 == w && f.stacks 14 == w && f.stacks 15 == [] &&
    f.stacks 2 == radixWord axis && f.stacks 8 == (binary color).reverse &&
    f.stacks 12 == []

#eval requireFixture "43: clusterAdmissionCheck" (fun _ => (clusterAdmissionCheck [] 0 0 4))
#eval requireFixture "44: clusterAdmissionCheck" (fun _ => (clusterAdmissionCheck [[1,2],[4,2],[0,3]] 1 2 5))
#eval requireFixture "45: clusterAdmissionCheck" (fun _ => (clusterAdmissionCheck [[1,2],[4,2],[0,3]] 0 0 0))

/-- Exercise the complete physical guard from live paths. The dense
word and original paths must survive; test acceptance and rejection,
repeated occurrences, simultaneous side checks, and sticky rejection. -/
def guardCheck (members bits : List Bool)
    (rows : List GIR.Complexity.ProducerLocalCheckSpec.CheckRow)
    (eta gamma : List Nat) (want : Bool) : Bool :=
  let p := compiled GIR.Complexity.ProducerAssignmentGuard.command 15 3
  let input : Fin 20 → List Bool := fun i =>
    if i = 15 then members.reverse else if i = 16 then bits.reverse
    else if i = 17 then GIR.Complexity.ProducerLocalCheckLoop.archive rows
    else if i = 18 then radixWords eta else if i = 19 then radixWords gamma else []
  let c : BitProgram.Cfg 16 20 _ := ⟨some p.entry,fun _ => false,input⟩
  let f := runFor p 50000 c
  f.pc.isNone && f.regs 11 == want &&
    f.stacks 3 == GIR.Complexity.ProducerAssignmentWord.dense members bits &&
    ([15,16,17,18,19] : List (Fin 20)).all (fun i => f.stacks i == input i)

#eval requireFixture "46: guardCheck" (fun _ => (guardCheck [] [] [] [] [] true))
#eval requireFixture "47: guardCheck" (fun _ => (guardCheck [true,false,true] [true,false]
  [⟨true,true,[0,0,1],[2]⟩] [2] [2] true))
#eval requireFixture "48: guardCheck" (fun _ => (guardCheck [true,false,true] [true,false]
  [⟨true,true,[0,0,1],[2]⟩] [3] [2] false))
#eval requireFixture "49: guardCheck" (fun _ => (guardCheck [true] [true]
  [⟨true,false,[0],[]⟩,⟨false,false,[],[]⟩] [0,0] [0,0] false))

end GIR.Complexity.ProducerControl.Fixtures
