import GIR.Complexity.Composition.ContractMachine
import Mathlib.Logic.Equiv.Fin.Basic

/-! Lower intrinsically numbered fragments to the explicit execution contract. -/
namespace Groundwork.TM
open Turing

namespace LabelCode
/-- Convert a nonempty label interval to the frozen program's max-plus-one
convention. Only the entry label is required to prove positivity. -/
def positive {A : Type} (a : LabelCode A) (entry : A) :
    A ≃ Fin (a.count - 1 + 1) :=
  a.equiv.trans (finCongr (by have h := (a.equiv entry).isLt; omega))

end LabelCode

namespace ContractMachine

/-- Lower the fragment using its own canonical label numbering. -/
def program (H : Host.FrIO) :
    GIR.Contract.V1.Program :=
  numberedConstructive H (H.code.positive H.entry)

theorem program_halts (H : Host.FrIO)
    (x y : List Bool) (t : Nat)
    (h : H.Within (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] []))) :
    GIR.Contract.V1.HaltsWithin (program H) x y t :=
  halts_within_constructive H (H.code.positive H.entry) x y t h

end ContractMachine
end Groundwork.TM
