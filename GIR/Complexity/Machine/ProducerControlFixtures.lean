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
import GIR.Complexity.Machine.ProducerSelectorBlockLoad
import GIR.Complexity.Machine.ProducerSelectorReplay
import GIR.Complexity.Machine.ProducerSelectorSourceBounds
import GIR.Complexity.Machine.PhysicalProducerComposition

/-! Diagnostic fixtures run the actual compiled fixed instruction table.
Fuel is only a test termination guard; it is not a machine cost theorem. -/
namespace GIR.Complexity.ProducerControl.Fixtures
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls
open GIR.Counting GIR.RobustRetrieval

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

#guard maskCheck 0 0
#guard maskCheck 0 3
#guard maskCheck 5 0
#guard maskCheck 5 2
#guard maskCheck 4 7
#guard maskCheck 4 4
#guard choiceCheck []
#guard choiceCheck [0]
#guard choiceCheck [2,0,3]
#guard choiceCheck [1,1,1]
#guard choiceCheck [2,3,2]
#guard choiceCheck [3,1,2]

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

#guard archiveCheck [] 0
#guard archiveCheck [] 3
#guard archiveCheck [0] 2
#guard archiveCheck [2,0,3] 0
#guard archiveCheck [2,0,3] 1
#guard archiveCheck [3,1,4,0] 5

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

#guard admissionCheck (loadChoices ports 3 4) (radixWords [2,0,5])
  (radixWords [2,0,5]) []
#guard admissionCheck (loadChoices ports 3 4) [] [] []
#guard admissionCheck (loadSingleton ports 3 4) [] (radixWord 0) []
#guard admissionCheck (loadSingleton ports 3 4) (List.replicate 7 true) (radixWord 7) []
#guard admissionCheck (loadAssignments ports 3 4) [] [] []
#guard admissionCheck (loadAssignments ports 3 4) (List.replicate 6 true)
  (List.replicate 6 true) (List.replicate 6 true)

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

#guard clusterWidthCheck [] 0
#guard clusterWidthCheck [0,1,2,0,3] 0
#guard clusterWidthCheck [7,7,0,2,7] 7
#guard clusterWidthCheck [0,1,2] 6
#guard clusterWidthCheck [3,3,3,3] 3

def digitQueryCheck (n : Nat) : Bool :=
  let p := compiled GIR.Complexity.ProducerDigitQuery.command 0 0
  let c : BitProgram.Cfg 3 3 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then radixWord n else []⟩
  let f := runFor p 20000 c
  f.pc.isNone &&
    f.stacks 0 == (SqrtLogSpace.DisjointReuse.binaryNat n).reverse &&
    f.stacks 1 == [] && f.stacks 2 == []

#guard digitQueryCheck 0
#guard digitQueryCheck 1
#guard digitQueryCheck 2
#guard digitQueryCheck 7
#guard digitQueryCheck 16

def indexedCheck (pre : List (List Bool)) (selected : List Bool)
    (rest : List (List Bool)) : Bool :=
  let p := compiled GIR.Complexity.ProducerIndexedRecord.command 0 1
  let c : BitProgram.Cfg 5 3 _ := ⟨some p.entry,fun _ => true,
    fun i => if i = 0 then ProgramEncoding.encodeRecords (pre++selected::rest)
      else if i = 2 then radixWord pre.length else []⟩
  let f := runFor p 20000 c
  f.pc.isNone && f.stacks 0 == ProgramEncoding.encodeRecords rest &&
    f.stacks 1 == selected.reverse && f.stacks 2 == []

#guard indexedCheck [] [false,true] [[true]]
#guard indexedCheck [[]] [] [[false,true]]
#guard indexedCheck [[true,false],[],[true,true]] [false,false,true] []
#guard indexedCheck [[false],[true,true]] [true,false] [[true],[]]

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

#guard columnCheck [] 0
#guard columnCheck [[1,2],[4,8],[0,3]] 0
#guard columnCheck [[1,2],[4,8],[0,3]] 1
#guard columnCheck [[9,0,4],[1,1,1],[7,6,2]] 2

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

#guard clusterAdmissionCheck [] 0 0 4
#guard clusterAdmissionCheck [[1,2],[4,2],[0,3]] 1 2 5
#guard clusterAdmissionCheck [[1,2],[4,2],[0,3]] 0 0 0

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

#guard guardCheck [] [] [] [] [] true
#guard guardCheck [true,false,true] [true,false]
  [⟨true,true,[0,0,1],[2]⟩] [2] [2] true
#guard guardCheck [true,false,true] [true,false]
  [⟨true,true,[0,0,1],[2]⟩] [3] [2] false
#guard guardCheck [true] [true]
  [⟨true,false,[0],[]⟩,⟨false,false,[],[]⟩] [0,0] [0,0] false


open GIR.Geography

/-- Run the actual selector constructor on unfiltered row records.
The expected result is the source specification, not a second call
to the implementation. Duplicate IDs, both side flags and row order
are checked independently of the existing guard fixtures. -/
def selectorCheck (rs : List (List Slot × Mask)) (axis color : Nat) : Bool :=
  let program := compiled GIR.Complexity.ProducerSelectorArchive.command 17 14
  let binary := SqrtLogSpace.DisjointReuse.binaryNat
  let input : Fin 20 → List Bool := fun i =>
    if i = 17 then ProgramEncoding.encodeRecords (rs.flatMap fun (b,u) =>
      GIR.Complexity.ProducerSelectorArchive.fields b u)
    else if i = 9 then radixWord axis
    else if i = 12 then (binary color).reverse else []
  let c : BitProgram.Cfg 19 20 _ := ⟨some program.entry,fun _ => false,input⟩
  let f := runFor program 50000 c
  let expected := ProgramEncoding.encodeRecords
    ((rs.map fun (b,u) => GIR.Complexity.ProducerLocalCheckSpec.row b u axis color).reverse.flatMap
      GIR.Complexity.ProducerLocalCheckSpec.CheckRow.fields)
  f.pc.isNone && f.stacks 14 == expected && f.stacks 17 == [] &&
    f.stacks 9 == input 9 && f.stacks 12 == input 12 &&
    GIR.Complexity.ProducerSelectorArchive.work.all (fun i => f.stacks i == [])

def selectorLeft : Slot := ⟨(0,0),0,([0,1],[0,2]),[false,true]⟩
def selectorRight : Slot := ⟨(0,1),0,([0,1],[0,2]),[true,false]⟩

#guard selectorCheck [] 0 0
#guard selectorCheck [([],[false,false])] 0 0
#guard selectorCheck [([selectorLeft,selectorLeft,selectorRight],[false,false])] 0 0
#guard selectorCheck [([selectorLeft,selectorRight],[true,false]),
  ([],[false,false]),([selectorLeft,selectorRight],[false,true])] 1 2


/-- The real cluster preparation, physical assignment enumeration and
guard are run as one fixed command on the convergence layout. Only the
unfiltered source and controller inputs are supplied. The observed
Boolean sequence is compared with the independent source check. -/
def clusterGuardCheck (p : Prepared) (a c : Nat) (es gs : List Nat) : Bool :=
  let visit : Cmd 280 224 := .seq PhysicalProducerComposition.assignmentGuard
    (.base (.atom (.push 53 PhysicalProducerComposition.accepted)))
  let cmd := .seq PhysicalProducerComposition.clusterAdmissionChecks
    (assignments PhysicalProducerComposition.assignment visit)
  let program := compiled cmd 54 53
  let input : Fin 224 → List Bool := fun i =>
    if i = 54 then ProgramEncoding.encodeRecords (GIR.Complexity.ProducerCoordinateColumn.preparedRows p)
    else if i = 56 then GIR.Complexity.ProducerSelectorArchive.source p
    else if i = 57 then radixWord a else if i = 208 then radixWord c
    else if i = 197 then radixWords es.reverse else if i = 202 then radixWords gs.reverse
    else []
  let state : BitProgram.Cfg 280 224 _ := ⟨some program.entry,fun _ => false,input⟩
  let result := runFor program 100000 state
  let members := p.placement.variables.map fun x => x[a]! == c
  let expected := (words (members.countP id)).map fun bits =>
    let truth := GIR.Complexity.ProducerAssignmentWord.dense members bits
    localChecks p (unpack p.keys.length p.blocks.length (es.map Int.ofNat))
      (unpack p.keys.length p.blocks.length (gs.map Int.ofNat)) a c (fun j => truth[j]!)
  result.pc.isNone && result.stacks 53 == expected.reverse &&
    result.stacks 56 == input 56 && result.stacks 57 == input 57 &&
    result.stacks 197 == input 197 && result.stacks 202 == input 202

def clusterGuardFixture : Prepared :=
  ⟨⟨3,1,[[0,1],[0,2]],[[0,1]],[selectorLeft,selectorRight]⟩,
    [[false,false]],[[selectorLeft,selectorLeft,selectorRight]],[],1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
#guard clusterGuardCheck clusterGuardFixture 0 0 [2] [2]

end GIR.Complexity.ProducerControl.Fixtures
