import Lean

/-! The single executable scale used by the uniform parameter schedule and asymptotic bounds. -/
namespace GIR.Complexity

/-- Selected once from the original ambient input size. -/
def scheduleScale (n : Nat) : Nat := max 3 ((n+2).log2.log2)

theorem scheduleScale_ge (n : Nat) : 3 ≤ scheduleScale n :=
  Nat.le_max_left _ _

#print axioms scheduleScale_ge

end GIR.Complexity
