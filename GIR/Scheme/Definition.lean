import GIR.Algebra.Interpretation
import GIR.Foundations.BitWords

open GIR.Algebra

/-! Executable data and operators required by geographic counting.
I is an incidence representation and H a decoded advice representation.
The counting engine neither inspects nor constructs either representation. -/
namespace GIR.Scheme
open GIR.RobustRetrieval

structure LinearTerm where
  varId : Nat
  coefficient : Int
  degree : Exponent
  deriving Repr

/-- Finite executable interface; correctness and locality are separate proof
obligations. Domains enumerate flat advice coordinates in public order. -/
structure Scheme (I H : Type) where
  width : Nat
  colors : Nat
  variables : List (List Nat)
  predicates : List (List Nat)
  incidences : List I
  edge : I → Nat × Nat
  positive : I → Bool
  terms : I → List LinearTerm
  adviceConstant : H → I → Int
  domains : List (List Int)
  unpack : List Int → H
  localChecks : H → H → Nat → Nat → (Nat → Bool) → Bool
  advice : (Nat → Bool) → H

end GIR.Scheme

namespace GIR.Counting
open GIR.Scheme

/-- The single marked linear construction, parameterized by its algebra. -/
def linearWith (a : MarkedAlgebra A) (s : Scheme I H) (eta : H)
    (axis : Nat) (remote : Bool) (i : I) (x : Nat → Bool) : A :=
  let c := if remote then 0 else s.adviceConstant eta i
  (s.terms i).foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      a.insert t.degree t.coefficient acc else acc) (a.constant s.width c)

end GIR.Counting

namespace GIR.Scheme

/-- Marked signed linear decoder, split by the designated coordinate. -/
def schemeLinearPart (s : Scheme I H) (eta : H) (axis : Nat) (remote : Bool)
    (i : I) (x : Nat → Bool) : Poly :=
  GIR.Counting.linearWith sparseAlgebra s eta axis remote i x

/-- Concrete sparse equation used by coefficient and locality proofs. -/
theorem schemeLinearPart_unfold (s : Scheme I H) (eta : H) (axis : Nat) (remote : Bool)
    (i : I) (x : Nat → Bool)  :
    schemeLinearPart s eta axis remote i x =
  (let u := s.width
    let c := if remote then 0 else s.adviceConstant eta i
    (s.terms i).foldl (fun acc t =>
      if (t.degree[axis]! != 0) == remote && x t.varId then
        insertTerm t.degree t.coefficient acc else acc) (scalar u c)) := rfl

end GIR.Scheme
