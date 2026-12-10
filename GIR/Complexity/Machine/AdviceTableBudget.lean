import GIR.Complexity.Machine.AdviceTableTraversal

/-! Charge physical advice traversal by the mask width, coefficient
bit budget, and number of entries, without an external runtime oracle. -/
namespace GIR.Complexity.AdviceTableTraversal
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open AdviceConstant (mass)

theorem payload_length (e : Mask × Int) :
    (payload e).length = 2*e.1.length+2*(binaryNat e.2.natAbs).length+9 := by
  rw [payload,encodeRecords_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem visit_cost_le (W B : Nat) (e : Mask × Int)
    (hw : e.1.length = W) (hm : e.2.natAbs ≤ 2^B) :
    6*(payload e).length+callbackCost W B e+7 ≤ 42*W+60*B+289 := by
  have h := binaryNat_length_le hm
  unfold callbackCost
  rw [payload_length,hw]
  omega

theorem budget_le (W B : Nat) (entries : List (Mask × Int))
    (hw : ∀ e ∈ entries, e.1.length = W) (hm : mass entries ≤ 2^B) :
    IndexedRecordTraversal.budget payload (callbackCost W B) entries ≤
      entries.length*(42*W+60*B+289) := by
  induction entries with
  | nil => simp [IndexedRecordTraversal.budget]
  | cons e es ih =>
    have h := hm
    simp only [AdviceConstant.mass,List.map_cons,List.sum_cons] at h
    have he : e.2.natAbs ≤ 2^B := by omega
    have hes : mass es ≤ 2^B := by unfold mass; omega
    have hc := visit_cost_le W B e (hw e (by simp)) he
    have ht := ih (fun e he => hw e (by simp [he])) hes
    simp only [IndexedRecordTraversal.budget_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

#print axioms payload_length
#print axioms visit_cost_le
#print axioms budget_le
end GIR.Complexity.AdviceTableTraversal
