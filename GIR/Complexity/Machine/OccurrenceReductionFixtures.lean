import GIR.Complexity.Machine.OccurrenceReductionMachine
import GIR.SAT.Reduction

/-! Small differential checks of the actual compiled producer, including
empty rows, unused variables, singleton groups and directed cycles.
The reference reducer is used only by the fixtures. -/
namespace GIR.Complexity.OccurrenceReductionFixtures
open OAI.Algorithms.SubexponentialSAT
open GIR.Counting GIR.Algebra GIR.Scheme

def expected (n : Nat) (rows : List (List Nat)) :
    List Bool × List Bool × List Bool × List Bool :=
  let f : Formula := rows.map (List.map fun c => (c/2,c%2 == 1))
  let r := GIR.SAT.Occurrence.reduce n f
  let reduced := r.formula.map (List.map fun l => 2*l.1+if l.2 then 1 else 0)
  (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) reduced,
    Encoding.encodeNat (n-r.unused),
    List.replicate (2*r.n) true,
    Encoding.encodeList Encoding.encodeNat r.originals)

def check (n : Nat) (rows : List (List Nat)) : Bool :=
  OccurrenceReductionMachine.runFixture 200000 n rows == some (expected n rows)

#guard check 0 []
#guard check 0 [[]]
#guard check 3 []
#guard check 3 [[0]]
#guard check 3 [[1,2],[0],[]]
#guard check 2 [[0,1,0],[3,2]]
end GIR.Complexity.OccurrenceReductionFixtures
