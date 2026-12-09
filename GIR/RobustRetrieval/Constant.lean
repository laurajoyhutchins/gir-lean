import GIR.RobustRetrieval.RobustRetrievalTable

/-! Low-order advice constant, independent of coefficient arithmetic. -/
namespace GIR.Linear
open GIR.RobustRetrieval

def constant (s : Mask) (d : Nat) (advice : Mask → Int) : Int :=
  signedFold s fun u => if weight u ≤ d then advice u else 0

end GIR.Linear
