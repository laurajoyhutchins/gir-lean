import GIR.Complexity.Parameters.SparsificationThreshold
import GIR.Complexity.Geography.PolyTScheduledWidth

namespace GIR.Complexity
open Groundwork PolyTScheduledWidth

theorem sparsificationThreshold_poly : PolyT (fun a : Ambient => sparsificationThreshold a.length) := by
  change PolyT (fun a : Ambient => 256 * (scheduleScale a.length)^2)
  exact PolyT.mul (PolyT.const (α := Ambient) 256) (PolyT.pow_const scale_poly 2)

#print axioms sparsificationThreshold_poly
end GIR.Complexity
