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
  let L := (Encoding.encodeList id (entries.map payload)).length
  let S := 2*(B+1)+s.length+L+suffix.length+(42*s.length+60*B+289)
  let R := fun es d => admitted s B es d ∧
    (Encoding.encodeList id (es.map payload)).length ≤ L
  have initial : R entries (clean r a s [] []) := ⟨⟨r,a,rfl,hmass,hw⟩,le_rfl⟩
  have hc : IndexedRecordTraversal.FoldContract outer callback payload
      (callbackCost s.length B) R observe (AdviceBucketEnvelope.step s) suffix := by
    intro e es d hd
    obtain ⟨n,next,hn,ha,hv,he⟩ := contract s B suffix e es d hd.1
    have hlen := hd.2
    change (Encoding.encodeList id ((e::es).map payload)).length ≤ L at hlen
    simp only [List.map_cons,Encoding.encodeList,List.length_cons,List.length_append,id_eq] at hlen
    exact ⟨n,next,hn,⟨ha,by omega⟩,hv,he⟩
  have hsize : ∀ es d, R es d →
      stackBits (RecordPrograms.afterTag outer d (es.map payload) suffix).stacks ≤
        2*(B+1)+s.length+L+suffix.length := by
    intro es d hd
    obtain ⟨q,b,rfl,hb,_⟩ := hd.1
    have hb' := clean_stackBits_le q b s [] [] B (by omega)
    have hf := IndexedRecordTraversal.afterTag_space_le outer (clean q b s [] []) (es.map payload) suffix
    have hlen := hd.2
    simp only [List.length_nil,Nat.add_zero] at hb'
    omega
  have safe : ∀ es d, R es d →
      stackBits (RecordPrograms.afterTag outer d (es.map payload) suffix).stacks ≤ S := by
    intro es d hd
    have hs := hsize es d hd
    dsimp [S]
    omega
  have room : ∀ e es d, R (e::es) d →
      stackBits (RecordPrograms.afterTag outer d ((e::es).map payload) suffix).stacks +
        (6*(payload e).length+callbackCost s.length B e+6) ≤ S := by
    intro e es d hd
    have hs := hsize (e::es) d hd
    obtain ⟨q,b,_,hb,hwidth⟩ := hd.1
    have hm : e.2.natAbs ≤ 2^B := by
      simp only [AdviceConstant.mass,List.map_cons,List.sum_cons] at hb
      omega
    have hcost := visit_cost_le s.length B e (hwidth e (by simp)) hm
    dsimp [S]
    omega
  obtain ⟨n,next,hn,hnext,hv,he⟩ :=
    IndexedRecordTraversal.loop_fold_peak_run outer callback payload (callbackCost s.length B)
      R observe (AdviceBucketEnvelope.step s) suffix S hc safe room entries (clean r a s [] []) initial
  obtain ⟨q,b,hbase,_,_⟩ := hnext.1
  rw [hbase,observe_clean,observe_clean] at hv
  change b = AdviceBucketEnvelope.scan s a entries at hv
  rw [hbase,hv] at he
  exact ⟨n,q,hn,he⟩

#print axioms typed_loop_peak_eval
#print axioms payload_length
#print axioms visit_cost_le
#print axioms budget_le
end GIR.Complexity.AdviceTableTraversal
