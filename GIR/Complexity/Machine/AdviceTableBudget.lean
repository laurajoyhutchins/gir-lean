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

/-- Canonical bucket widths plus the live query and two framed words
are the entire clean advice-state footprint. -/
theorem clean_stackBits_le (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail bits : List Bool) (B : Nat) (hm : a.positive+a.negative ≤ 2^B) :
    stackBits (clean r a s tail bits).stacks ≤ 2*(B+1)+s.length+tail.length+bits.length := by
  have hp := binaryNat_length_le (show a.positive ≤ 2^B by omega)
  have hn := binaryNat_length_le (show a.negative ≤ 2^B by omega)
  simp [stackBits,Fin.sum_univ_succ,clean,work]
  omega

/-- The actual ordered advice loop has a peak bound depending on the
initial encoded archive, two bounded buckets, the query, and one visit
allowance. Callback time is NOT summed in the space bound. -/
theorem typed_loop_peak_eval (s : Mask) (B : Nat) (a : SignedTotals)
    (entries : List (Mask × Int)) (r : Fin 21 → Bool) (suffix : List Bool)
    (hmass : a.positive+a.negative+mass entries ≤ 2^B)
    (hw : ∀ e ∈ entries, e.1.length = s.length) :
    let L := (Encoding.encodeList id (entries.map payload)).length
    let S := 2*(B+1)+s.length+L+suffix.length+(42*s.length+60*B+289)
    ∃ n q, n ≤ 1+IndexedRecordTraversal.budget payload (callbackCost s.length B) entries ∧
      ProducerControl.PeakEval S (RecordPrograms.loop outer callback) n
        (RecordPrograms.afterTag outer (clean r a s [] []) (entries.map payload) suffix)
        (RecordPrograms.state outer (clean q (AdviceBucketEnvelope.scan s a entries) s [] [])
          false true false suffix []) := by
  dsimp only
  have hi : admitted s B entries (clean r a s [] []) := ⟨r,a,rfl,hmass,hw⟩
  have workspace_bound : ∀ es d, admitted s B es d →
      stackBits (IndexedRecordTraversal.workspace outer d).stacks ≤ 2*(B+1)+s.length := by
    intro es d hd
    obtain ⟨q,b,rfl,hb,_⟩ := hd
    have hf := clean_stackBits_le (controls q false true false) b s [] [] B (by omega)
    rw [IndexedRecordTraversal.workspace,outer_state_clean]
    simpa using hf
  have visit_bound : ∀ e ∈ entries, 6*(payload e).length+callbackCost s.length B e+6 ≤
      42*s.length+60*B+289 := by
    intro e he
    have hm : e.2.natAbs ≤ mass entries := by
      unfold mass
      exact List.single_le_sum (fun x _ => Nat.zero_le x) e.2.natAbs (List.mem_map.mpr ⟨e,he,rfl⟩)
    have hc := visit_cost_le s.length B e (hw e he) (by omega)
    omega
  obtain ⟨n,next,hn,hnext,hv,he⟩ :=
    IndexedRecordTraversal.loop_fold_peak_uniform_run outer callback payload (callbackCost s.length B)
      (admitted s B) observe (AdviceBucketEnvelope.step s) suffix
      (2*(B+1)+s.length) (42*s.length+60*B+289)
      (contract s B suffix) workspace_bound entries (clean r a s [] []) hi visit_bound
  obtain ⟨q,b,hbase,_,_⟩ := hnext
  rw [hbase,observe_clean,observe_clean] at hv
  change b = AdviceBucketEnvelope.scan s a entries at hv
  rw [hbase,hv] at he
  exact ⟨n,q,hn,he⟩

#print axioms typed_loop_peak_eval
#print axioms payload_length
#print axioms visit_cost_le
#print axioms budget_le
end GIR.Complexity.AdviceTableTraversal
