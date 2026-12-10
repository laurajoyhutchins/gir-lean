import ToTuring.Lib.Int
import ToTuring.Lib.List3
import ToTuring.Lib.Table
import ToTuring.Poly.IsPoly
import ToTuring.Machine.Host

/-! Isolated compatibility probe. No GIR runtime or counting claim. -/
namespace GIR.AnthropicProbe
open Groundwork

theorem signedAdd : PolyT (fun p : Int × Int => p.1 + p.2) := by
  fun_prop

theorem signedMul : PolyT (fun p : Int × Int => p.1 * p.2) := by
  fun_prop

#check PolyT.foldl
#check IsPolyT.foldWhile_step
#check exists_tm
#print axioms signedAdd
#print axioms signedMul
#print axioms exists_tm
end GIR.AnthropicProbe
