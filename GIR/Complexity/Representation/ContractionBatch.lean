import GIR.Complexity.Representation.SignedTotals
import GIR.Algebra.PolynomialMass

/-! Typed contraction batches for the mathematical enumeration and receipt
proofs. No encoded term, unary axis, frame, or historical machine cost is
part of this representation. The canonical executable is the PolyT counter. -/
namespace GIR.Complexity.ContractionBatch
open GIR.Algebra

structure Batch where
  axis : Nat
  terms : List (Exponent × Int)

def Batch.mass (b : Batch) : Nat := (b.terms.map (fun t => t.2.natAbs)).sum

def Batch.value (cap : Nat) (b : Batch) : Int :=
  ((b.terms.filter fun t => GIR.Algebra.owner cap t.1 == some b.axis).map Prod.snd).sum

def totalMass (bs : List Batch) : Nat := (bs.map Batch.mass).sum

end GIR.Complexity.ContractionBatch
