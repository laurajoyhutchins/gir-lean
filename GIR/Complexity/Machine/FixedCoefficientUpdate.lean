import GIR.Complexity.Machine.FixedCoefficientOffset
import GIR.Complexity.Representation.FixedCoefficientArithmetic
import OAI.Algorithms.SubexponentialSAT.BinaryPrograms
import OAI.Algorithms.SubexponentialSAT.ModularPrograms
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram

/-! Concrete linked update candidate. The physical cell starts reversed
on arithmetic port 0 and the contribution forward on port 1. Existing
unsigned adder, comparison, subtraction, and zero test programs perform
the arithmetic. There are no host integer instructions. Admitted inputs
must satisfy the fixed-width mass reservation; the complete arithmetic
trace/refinement and prefix-space proof remain qualification obligations. -/
namespace GIR.Complexity.FixedCoefficientUpdate
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls BitProgram

abbrev ArithmeticCode := Cmd 11 6

def arithmeticAtom (a : StructuredProgram.Atom 11 6) : ArithmeticCode := .base (.atom a)
def arithmeticRegs : Fin 8 → Fin 11 := Fin.castAdd 3

def transferAt (src dst : Fin 6) : ArithmeticCode :=
  .call (StackRoutines.transferProgram src dst 0 1)

def copyAt (src dst : Fin 6) : ArithmeticCode :=
  .call (StackRoutines.copyProgram src dst 5 0 1)

def unpack : ArithmeticCode :=
  .seq (transferAt 0 2) (.seq (arithmeticAtom (.pop 2 8 0))
    (.seq (arithmeticAtom (.pop 1 9 0)) (arithmeticAtom (.bxor 10 8 9))))

/-- The recovered adder returns the reversed result on port zero.
Its final carry is absent when the signed magnitude bound is satisfied. -/
def addMagnitude : ArithmeticCode :=
  .seq (arithmeticAtom (.set 0 false))
    (.call (ProgramLinking.liftProgram BinaryPrograms.Add.program arithmeticRegs ![2,1,0]))

def compareMagnitude : ArithmeticCode :=
  .seq (copyAt 2 3) (.seq (copyAt 1 4)
    (.call (ProgramLinking.liftProgram BinaryCompareProgram.Compare.program arithmeticRegs ![3,4])))

/-- Subtract the smaller magnitude, using the original fixed-width
subtractor. Register 8 carries the sign of the larger operand. -/
def subtractMagnitude (rightLarger : Bool) : ArithmeticCode :=
  let left : Fin 6 := if rightLarger then 1 else 2
  let right : Fin 6 := if rightLarger then 2 else 1
  .seq (if rightLarger then arithmeticAtom (.copy 8 9) else .base .skip)
    (.seq (arithmeticAtom (.set 0 false))
      (.seq (.call (ProgramLinking.liftProgram ModularPrograms.subtractLEProgram
        arithmeticRegs ![left,right,3])) (transferAt left 0)))

def subtractOrdered : ArithmeticCode :=
  .seq compareMagnitude (.ite 0 (subtractMagnitude true) (subtractMagnitude false))

/-- The zero test preserves its word and clears the scratch. Zero is
always encoded with a false sign, including opposite-sign cancellation. -/
def finish : ArithmeticCode :=
  .seq (.call (ProgramLinking.liftProgram CounterPrograms.zeroProgram
    (Fin.castAdd 8) ![0,3]))
    (.seq (.ite 2 (arithmeticAtom (.set 8 false)) (.base .skip))
      (.seq (transferAt 0 3) (.seq (arithmeticAtom (.push 3 8)) (transferAt 3 0)))))

def signedAdd : ArithmeticCode :=
  .seq unpack (.seq (.ite 10 subtractOrdered addMagnitude) finish)

def signedAddProgram := compiled signedAdd 0 0

abbrev Data := StructuredProgram.State 11 13
abbrev Code := Cmd 11 13

def accessRegs : Fin 2 → Fin 11 := Fin.castAdd 9
def accessPorts : Fin 5 → Fin 13 := ![0,1,2,3,4]
def offsetRegs : Fin 5 → Fin 11 := Fin.castAdd 6
def offsetPorts : Fin 5 → Fin 13 := ![10,11,3,1,12]
def arithmeticPorts : Fin 6 → Fin 13 := ![4,5,6,7,8,9]

def prepareOffset : Code :=
  liftCommand FixedCoefficientOffset.command 0 3 offsetRegs offsetPorts
def openCell : Code :=
  liftCommand FixedCoefficientAccess.openCell 0 4 accessRegs accessPorts
def addCell : Code :=
  .call (ProgramLinking.liftProgram signedAddProgram id arithmeticPorts)
def closeCell : Code :=
  liftCommand FixedCoefficientAccess.closeCell 4 0 accessRegs accessPorts

/-- The actual linked command consumes a binary cell index, unary width,
and fixed-width contribution. It produces the updated table in place.
No sparse exponent comparisons or record cancellation are executed. -/
def command : Code := .seq prepareOffset (.seq openCell (.seq addCell closeCell))
def program := compiled command 0 0

theorem accessPorts_inj : Function.Injective accessPorts := by decide
theorem offsetPorts_inj : Function.Injective offsetPorts := by decide
theorem arithmeticPorts_inj : Function.Injective arithmeticPorts := by decide

#print axioms accessPorts_inj
#print axioms offsetPorts_inj
#print axioms arithmeticPorts_inj
end GIR.Complexity.FixedCoefficientUpdate
