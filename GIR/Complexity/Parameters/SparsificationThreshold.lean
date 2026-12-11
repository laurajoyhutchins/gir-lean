import GIR.Complexity.Parameters.Scale

namespace GIR.Complexity

def sparsificationThreshold (n : Nat) : Nat := 256*(scheduleScale n)^2

end GIR.Complexity
