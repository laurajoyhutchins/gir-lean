import GIR.Complexity.Composition.PolyTDenseTraversalResources

/-! Test-only contraction sentinel, not a GIR contraction implementation.
Exercise the actual outer traversal with two radix choices, two axes and
three admitted masks; also check the zero-cap and empty-domain boundaries. -/
open Groundwork GIR.Complexity.PolyTDenseTraversal

private def traversalFixture (cap : Nat) : PreparedOutput :=
  (((2,1,[],[],[]),[[]],[[((0,0),0,([],[]),[])]],
    [((0,0),0,[],true,[]),((0,1),0,[],false,[])],0),cap)

private def sentinel : Contraction := Stepped.ofFun (fun _ => (1 : Int))
private def negativeSentinel : Contraction := Stepped.ofFun (fun _ => (-1 : Int))
private def observed (D : Contraction) (p : PreparedOutput) : Option Nat :=
  (body D).out ((body D).run p 1000)

#guard radices (traversalFixture 1) == [2]
#guard width (traversalFixture 1) == 2
#guard incidences (traversalFixture 1) == 2
#guard observed sentinel (traversalFixture 1) == some 24
#guard observed sentinel (traversalFixture 0) == some 8
#guard observed negativeSentinel (traversalFixture 1) == some 0
#guard observed sentinel ((((2,1,[],[],[]),[],[],[],0),0) : PreparedOutput) == some 2
