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
private def binaryIndexF : CNF := ⟨257,[[(0,true),(1,false),(2,true)],
  [(7,false),(8,true),(15,false)],[(16,true),(255,false),(256,true)],[],
  [(256,false),(256,true)]]⟩
#guard binaryIndex 0 == [false]
#guard binaryIndex 1 == [true,true,false]
#guard binaryIndex 2 == [true,false,true,true,false]
#guard (binaryIndex 255).length == 17
#guard (binaryIndex 256).length == 19
#guard parse (encodeCNF binaryIndexF) == raw binaryIndexF

end GIR.Contract.V1.CounterTests
