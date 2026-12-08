import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CNFNormalize
import GIR.CNF.Syntax

/-! Candidate raw-list boundary. This does not serialize a Finset or establish
the occurrence-copy reduction theorem. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

variable {n : Nat}

/-- Preserve literal positions, sign, empty clauses, and the ambient dimension. -/
def toGIR (F : RawCNF n) : GIR.CNF.Formula :=
  F.map (fun C => C.map (fun l => (l.variable.val, l.positive)))

def extend (a : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then a ⟨i, h⟩ else false

def evalList (a : Nat → Bool) (F : GIR.CNF.Formula) : Bool :=
  F.all (fun C => C.any (fun l => a l.1 == l.2))

theorem eval_toGIR (F : RawCNF n) (a : Fin n → Bool) :
    evalList (extend a) (toGIR F) = OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval a (ExecCNF.formulaSet F) := by
  rw [eval_formulaSet]
  simp [evalList, toGIR, extend, OAI.Algorithms.SubexponentialSAT.SAT.Literal.eval, List.all_map, List.any_map, Function.comp_def]

/-- Exact count of the converted syntax over the original ambient universe. -/
theorem count_toGIR (F : RawCNF n) :
    (Finset.univ.filter (fun a : Fin n → Bool =>
      evalList (extend a) (toGIR F) = true)).card = rawCount F := by
  simp only [eval_toGIR, rawCount, OAI.Algorithms.SubexponentialSAT.SAT.count, OAI.Algorithms.SubexponentialSAT.SAT.satisfyingAssignments]

#print axioms eval_toGIR
#print axioms count_toGIR

end GIR.SAT.Sparsification
