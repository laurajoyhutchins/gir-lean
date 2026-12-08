import GIR.Complexity.Representation.OwnerScan
import GIR.Complexity.Representation.SignedTotals

namespace GIR.Complexity
open GIR.Counting

/-- Every term is visited in original order. No pre-filtered list or
precomputed owner flag is admitted by this specification. -/
def ownedScanFold (cap axis : Nat) (p : Poly) (s : SignedTotals) : SignedTotals :=
  p.foldl (fun acc t => if ownerScan cap axis t.1 then acc.addInt t.2 else acc) s

theorem ownedScanFold_eq (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    ownedScanFold cap axis p s = ownedTotals cap axis p s := by
  simp only [ownedScanFold,ownedTotals,ownerScan_beq]

theorem ownedScanFold_value (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    (ownedScanFold cap axis p s).value = s.value +
      ((p.filter fun t => owner cap t.1 == some axis).map Prod.snd).sum := by
  rw [ownedScanFold_eq,ownedTotals_value]

theorem ownedScanFold_mass (cap axis : Nat) (p : Poly) (s : SignedTotals) :
    (ownedScanFold cap axis p s).positive+(ownedScanFold cap axis p s).negative ≤
      s.positive+s.negative+(p.map (fun t => t.2.natAbs)).sum := by
  rw [ownedScanFold_eq]
  exact ownedTotals_mass cap axis p s

/-- Numeric envelope for the actual reused copy/transfer/comparison/flag
sequence. This inequality alone is not a trace theorem. -/
theorem ownerCallback_cost (C L : Nat) :
    (7*C+5)+(3*L+3)+(10*max C L+6)+1 ≤ 17*C+13*L+15 := by
  have h : max C L ≤ C+L := by omega
  omega

example : ownedScanFold 2 1 [([3,2],-9),([2,0],100),([5,1],4),([5],99)] ⟨0,0⟩ = ⟨4,9⟩ := by decide

#print axioms ownedScanFold_eq
#print axioms ownedScanFold_value
#print axioms ownedScanFold_mass
#print axioms ownerCallback_cost
end GIR.Complexity
