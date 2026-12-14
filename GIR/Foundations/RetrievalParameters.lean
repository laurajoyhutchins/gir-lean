import Lean

/-! Shared exact numerical retrieval width. The sparsifier and geometric
construction use the same formula without importing one another's proofs. -/
namespace GIR.RobustRetrieval

/-- Explicit k of order q^2 log q. All arithmetic is exact. -/
def universalK (q : Nat) : Nat := q*(2*(q*(32*(q.log2+1))))

end GIR.RobustRetrieval
