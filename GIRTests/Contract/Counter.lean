import GIR.Complexity.Composition.ContractGIRBridge
open GIR.Contract.V1 Groundwork
open GIR.Complexity.ContractInput GIR.Complexity.RawCounter
open GIR.Complexity.ContractGIRBridge

namespace GIR.Contract.V1.CounterTests

private def emptyF : CNF := ⟨0,[]⟩
private def emptyClause : CNF := ⟨0,[[]]⟩
private def narrowF : CNF := ⟨3,[[(0,true),(2,false),(0,true)],[],[(1,false)]]⟩
private def wideF : CNF := ⟨2,[[(0,true),(0,true),(0,true),(0,true)]]⟩
private def wideTaut : CNF := ⟨2,[[(0,true),(0,false),(1,true),(1,true)]]⟩
private def wideEmpty : CNF := ⟨2,[[],[(0,true),(0,false),(1,true),(1,true)]]⟩
private def wideConj : CNF := ⟨3,[[(0,true),(0,true),(1,false),(1,false)],[(0,false)]]⟩

#guard parse (encodeCNF emptyF) == (0,[])
#guard parse (encodeCNF emptyClause) == (0,[[]])
#guard parse (encodeCNF narrowF) == (3,[[(0,true),(2,false),(0,true)],[],[(1,false)]])
#guard parse (encodeCNF wideF) == raw wideF
#guard parse (encodeCNF wideConj) == raw wideConj
#guard narrow (parse (encodeCNF narrowF))
#guard !(narrow (parse (encodeCNF wideF)))
-- The artificial narrow result tests dispatch only, not GIR correctness.
private def sentinel : Stepped Raw Nat := Stepped.ofFun (fun _ => 17)
private def probe := counter sentinel parse
#guard probe.out (probe.run (encodeCNF narrowF) 3) == some 17
#guard probe.out (probe.run (encodeCNF wideF) 3) == some 2
#guard probe.out (probe.run (encodeCNF wideTaut) 3) == some 4
#guard probe.out (probe.run (encodeCNF wideEmpty) 3) == some 0
#guard probe.out (probe.run (encodeCNF wideConj) 4) == some 2

-- Binary index boundaries, repeated literals, both signs, and empty clauses.
def binaryIndexF : CNF := ⟨257,[[(0,true),(1,false),(2,true)],
  [(7,false),(8,true),(15,false)],[(16,true),(255,false),(256,true)],[],
  [(256,false),(256,true)]]⟩
#guard binaryIndex 0 == [false]
#guard binaryIndex 1 == [true,true,false]
#guard binaryIndex 2 == [true,false,true,true,false]
#guard (binaryIndex 255).length == 17
#guard (binaryIndex 256).length == 19
#guard parse (encodeCNF binaryIndexF) == raw binaryIndexF

-- Reference semantics and exact wire examples formerly in ContractChecks.
#guard cnfCount emptyF == 1
#guard cnfCount emptyClause == 0
#guard cnfCount ⟨3, []⟩ == 8
#guard cnfCount ⟨2, [[(0, true), (0, false)]]⟩ == 4
#guard cnfCount ⟨2, [[(0, true), (0, true)]]⟩ == 2
#guard cnfCount ⟨2, [[(0, true)], [(0, false)]]⟩ == 0
#guard occurrences ⟨2, [[(0, true), (0, false), (0, true)]]⟩ 0 == 3
#guard encodeCNF emptyF == [false,false]
#guard encodeCNF ⟨1, [[(0,true)]]⟩ == [true,false,true,false,true,false,false,true]
#guard encodeAnswer 0 == [false]
#guard encodeAnswer 6 == [false,true,true]

end GIR.Contract.V1.CounterTests

-- Machine stack orientation checks, maintained in the canonical test module.
namespace GIR.Contract.V1.Fixtures

open Turing.TM2.Stmt

def echo : Program where
  stackMax := 0
  labelMax := 0
  stateMax := 0
  inputStack := 0
  outputStack := 0
  main := 0
  initialState := 0
  m _ := halt

/-- Each label execution pops one bit and pushes it on the other stack.
    On empty input the state returns to zero and the machine halts. -/
def reverse : Program where
  stackMax := 1
  labelMax := 0
  stateMax := 2
  inputStack := 0
  outputStack := 1
  main := 0
  initialState := 0
  m _ := pop 0 (fun _ b => match b with
    | none => 0
    | some false => 1
    | some true => 2)
    (branch (fun v => v == 0) halt
      (push 1 (fun v => v == 2) (goto fun _ => 0)))

def traceSteps (P : Program) : Nat → Option P.toFinTM2.Cfg → Option P.toFinTM2.Cfg
  | 0, c => c
  | n + 1, c => traceSteps P n (c.bind P.toFinTM2.step)

def resultAt (P : Program) (w : Word) (steps : Nat) : Option Word := do
  let c ← traceSteps P steps (some (Turing.initList P.toFinTM2 w))
  if c.l.isNone then some (c.stk P.outputStack) else none

#guard resultAt echo [true,false,false] 1 == some [true,false,false]
#guard resultAt reverse [true,false,false] 4 == some [false,false,true]
#guard resultAt reverse [true,false,false] 3 == none

end GIR.Contract.V1.Fixtures
