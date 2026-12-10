import GIR.Algebra.DensePairUpdate
import GIRSignedFold
import ToTuring.Lib.List3
import ToTuring.Lib.Unary

/-! Compile the actual dense pair update by the recovered PolyT
closure library. The destination is already supplied at this boundary;
numeric target generation and the outer traversal are not certified
by this theorem. No register or stack placement is specified here. -/
namespace GIR.Complexity.PolyTDensePair
open Groundwork GIR.Algebra.DensePairUpdate

abbrev Input := Option Nat × Int × Int × List Int

theorem update_poly :
    PolyT (fun p : Input => applyPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hlist : PolyT (fun p : Input => p.2.2.2) := by fun_prop
  have hr : PolyT (fun p : Input => List.range p.2.2.2.length) :=
    PolyT.range (Unary.of_length hlist)
  have hbody : PolyT (fun q : Input × Nat =>
    if q.1.1 = some q.2 then
      q.1.2.2.2.getD q.2 0 + q.1.2.1*q.1.2.2.1
    else q.1.2.2.2.getD q.2 0) := by
    fun_prop
  exact (PolyT.map hbody hr).congr fun p =>
    (applyPair_eq_map p.1 p.2.1 p.2.2.1 p.2.2.2).symm

/-- The right coefficient lookup belongs to the same operation, rather
than an uncharged host callback. The caller retains its left coefficient
throughout the row. -/
abbrev RowInput := Option Nat × Int × Nat × List Int × List Int

theorem row_update_poly : PolyT (fun p : RowInput =>
    applyPair p.1 p.2.1 (p.2.2.2.1.getD p.2.2.1 0) p.2.2.2.2) := by
  exact PolyT.comp
    (g := fun p : RowInput => (p.1,p.2.1,p.2.2.2.1.getD p.2.2.1 0,p.2.2.2.2))
    update_poly (by fun_prop)

#print axioms update_poly
#print axioms row_update_poly
end GIR.Complexity.PolyTDensePair
