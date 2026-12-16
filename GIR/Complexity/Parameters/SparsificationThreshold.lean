import GIR.Complexity.Parameters.Scale

namespace GIR.Complexity

abbrev sparsificationThresholdAt (s : Nat) : Nat := 256*s^2

def sparsificationThreshold (n : Nat) : Nat :=
  sparsificationThresholdAt (scheduleScale n)

end GIR.Complexity
