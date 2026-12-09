import Lean

/-! Shared mismatch-bit specification, independent of physical factor construction. -/
namespace GIR.Complexity.PhysicalRetrievalFactor

def mismatchBits (x y : List Nat) : List Bool :=
  List.zipWith (fun a b => !(a == b)) x y

end GIR.Complexity.PhysicalRetrievalFactor
