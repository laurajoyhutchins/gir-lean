import Lean

/-! Shared exact numerical retrieval width. The sparsifier and geometric
construction use the same formula without importing one another's proofs. -/
namespace GIR.RobustRetrieval

/-- The tail argument admits any number of certified doublings.
The width is a multiple of q, independently of the numerator p. -/
def widthForDoublings (q t : Nat) : Nat := q*(2*(q*t))

/-- The degree-one exponent envelope for the packet prefactor,
derived in AdviceBound from q, width and packet size. -/
def retrievalDoublings (q : Nat) : Nat := 14+7*(q.log2+1)

/-- Canonical executable width, using the packet prefactor certificate
instead of the previous surplus factor 32*(log2(q)+1). -/
def universalK (q : Nat) : Nat := widthForDoublings q (retrievalDoublings q)

theorem retrievalDoublings_le (q : Nat) :
    retrievalDoublings q ≤ 32*(q.log2+1) := by
  unfold retrievalDoublings
  omega

theorem universalK_pos (q : Nat) (hq : 0 < q) : 0 < universalK q := by
  unfold universalK widthForDoublings retrievalDoublings
  exact Nat.mul_pos hq (Nat.mul_pos (by decide) (Nat.mul_pos hq (by omega)))

end GIR.RobustRetrieval
