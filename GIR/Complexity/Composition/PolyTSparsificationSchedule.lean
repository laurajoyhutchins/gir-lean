import GIR.Complexity.Parameters.SparsificationThreshold
import GIR.Complexity.Geography.PolyTScheduledWidth

namespace GIR.Complexity
open Groundwork PolyTScheduledWidth

theorem sparsificationThreshold_poly : PolyT (fun a : Ambient => sparsificationThreshold a.length) := by
  unfold sparsificationThreshold
  simpa only [Nat.pow_two] using
    (PolyT.mul (PolyT.const (α := Ambient) 256) (PolyT.mul scale_poly scale_poly))

#print axioms sparsificationThreshold_poly
end GIR.Complexity
