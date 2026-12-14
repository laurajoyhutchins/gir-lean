import GIR.SAT.Sparsification.Bridge
import GIR.Foundations.ModelSpace

/-! The typed SAT count and GIR's finite binary-word model count describe
the same assignments, including unused variables. This is a proof-only
representation bridge, not a new counting implementation. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.RobustRetrieval GIR.ModelSpace

variable {n : Nat}

def listModelCount (n : Nat) (f : GIR.CNF.Formula) : Nat :=
  ((words n).filter fun w => evalList (fun j => w[j]!) f).length

private theorem encode_read (a : Fin n → Bool) (j : Nat) (hj : j < n) :
    (encodeAssignment a)[j]! = extend a j := by
  have hb : j < (encodeAssignment a).length := by simpa [encodeAssignment] using hj
  rw [getElem!_pos (encodeAssignment a) j hb]
  simp [encodeAssignment, extend, hj]

theorem encode_eval (F : RawCNF n) (a : Fin n → Bool) :
    evalList (fun j => (encodeAssignment a)[j]!) (toGIR F) =
      evalList (extend a) (toGIR F) := by
  have hp (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) :
      (encodeAssignment a)[l.variable.val]! = extend a l.variable.val :=
    encode_read a _ l.variable.isLt
  simp only [evalList, toGIR, List.all_map, List.any_map, Function.comp_def, hp]

/-- The upstream and GIR reference counts instantiate the common
indexed assignment correspondence. -/
theorem rawCount_eq_listModelCount (F : RawCNF n) :
    rawCount F = listModelCount n (toGIR F) := by
  classical
  rw [← count_toGIR F]
  exact indexedCount_eq_list (words n) _ _ (mem_words n) (words_nodup n)
    (encode_eval F)

#print axioms rawCount_eq_listModelCount
end GIR.SAT.Sparsification
