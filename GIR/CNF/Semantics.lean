import GIR.CNF.Syntax
import GIR.Foundations.BitWords

/-! Finite CNF satisfaction and exhaustive reference model count. Independent of retrieval, reduction and the fast counter. -/
namespace GIR.CNF
open GIR.RobustRetrieval (words)

/-- The literal truth value in the ordinary finite CNF semantics. -/
def satisfiesCNF (f : Formula) (x : Nat → Bool) : Bool :=
  f.all fun row => row.any fun l => x l.1 == l.2

def modelCount (n : Nat) (f : Formula) : Nat :=
  ((words n).filter fun w => f.all fun row => row.any fun l => w[l.1]! == l.2).length

end GIR.CNF
