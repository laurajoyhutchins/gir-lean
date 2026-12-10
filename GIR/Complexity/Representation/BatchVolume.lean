import GIR.Complexity.Asymptotics.BatchVolumeArithmetic
import GIR.Complexity.Representation.BatchRecordModel

/-! Apply the numeric bounds to the actual nested record encoding and the
existing consumer's instruction-budget functions. All constraints are on
physical records, not on a semantic count or the signed net sum. -/
namespace GIR.Complexity.BatchVolume
open OAI.Algorithms.SubexponentialSAT
open ProgramEncoding
open ContractionBatch (Batch)
open BatchVolumeArithmetic

def termWithin (W H L : Nat) (w : TermWords) : Prop :=
  w.magnitude.length ≤ L ∧ w.coordinates.length ≤ W ∧
    ∀ c ∈ w.coordinates, c.length ≤ H

def batchWithin (W H L S : Nat) (b : Batch) : Prop :=
  b.axis < W ∧ b.terms.length ≤ S ∧ ∀ w ∈ b.terms, termWithin W H L w

theorem coordinate_frame_le (W H L : Nat) (w : TermWords) (h : termWithin W H L w) :
    (encodeRecords w.coordinates).length ≤ coordinateFrame W H := by
  rw [encodeRecords_length]
  have hs := sum_le_count_mul w.coordinates List.length H h.2.2
  have hn := h.2.1
  have hm := Nat.mul_le_mul_right H hn
  unfold coordinateFrame
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem term_length_le (W H L : Nat) (w : TermWords) (h : termWithin W H L w) :
    w.payload.length ≤ termPayload W H L := by
  rw [TermWords.payload_length]
  exact term_payload_le W H L _ _ _ h.1 h.2.1
    (sum_le_count_mul w.coordinates List.length H h.2.2)

theorem batch_length_le (W H L S : Nat) (b : Batch) (h : batchWithin W H L S b) :
    b.payload.length ≤ batchPayload W H L S := by
  unfold Batch.payload Batch.axisWord
  simp only [List.length_append,Encoding.length_frame,List.length_replicate,encodeRecords_length,List.map_map,List.length_map]
  have hs : ∀ z ∈ b.terms.map (fun w => w.payload.length), z ≤ termPayload W H L := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact term_length_le W H L w (h.2.2 w hw)
  have hb := batch_payload_le W H L S b.axis (b.terms.map (fun w => w.payload.length)) h.1
    (by simpa using h.2.1) hs
  simp only [List.length_map] at hb
  simp only [Function.comp_def] at *
  omega

theorem stream_length_le (W H L S J : Nat) (bs : List Batch) (hn : bs.length ≤ J)
    (h : ∀ b ∈ bs, batchWithin W H L S b) :
    (encodeRecords (bs.map Batch.payload)).length ≤ streamBits W H L S J := by
  rw [encodeRecords_length,List.map_map]
  have hs : ∀ z ∈ bs.map (fun b => b.payload.length), z ≤ batchPayload W H L S := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact batch_length_le W H L S b (h b hb)
  have ht := stream_bits_le W H L S J (bs.map (fun b => b.payload.length)) (by simpa using hn) hs
  simpa only [List.length_map,Function.comp_def] using ht

theorem term_cost_le (C W H K : Nat) (cap : List Bool) (axis : Nat) (w : TermWords)
    (hc : cap.length ≤ C) (ha : axis < W) (h : termWithin W H (K+1) w) :
    6*w.payload.length+TermMachine.cost cap axis w (K+1)+7 ≤ termAllowance C W H (K+1) := by
  unfold TermMachine.cost
  exact term_allowance_le C W H (K+1) _ _ _ _ _ hc ha
    (term_length_le W H (K+1) w h) h.1 (coordinate_frame_le W H (K+1) w h)

theorem batch_cost_le (C W H K S : Nat) (cap : List Bool) (b : Batch)
    (hc : cap.length ≤ C) (h : batchWithin W H (K+1) S b) :
    6*b.payload.length+ContractionStream.callbackBudget cap K b+7 ≤
      batchAllowance C W H (K+1) S := by
  let costs := b.terms.map (fun w => 6*w.payload.length+TermMachine.cost cap b.axis w (K+1)+7)
  have hcost : ∀ z ∈ costs, z ≤ termAllowance C W H (K+1) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact term_cost_le C W H K cap b.axis w hc h.1 (h.2.2 w hw)
  have hb := batch_allowance_le C W H (K+1) S b.axis b.payload.length costs h.1
    (batch_length_le W H (K+1) S b h) (by simpa [costs] using h.2.1) hcost
  unfold ContractionStream.callbackBudget ContractionBatch.budget PolynomialMachine.budget
    IndexedRecordTraversal.budget
  dsimp [costs] at hb ⊢
  omega

theorem stream_cost_le (C W H K S J : Nat) (cap : List Bool) (bs : List Batch)
    (hc : cap.length ≤ C) (hn : bs.length ≤ J)
    (h : ∀ b ∈ bs, batchWithin W H (K+1) S b) :
    4+ContractionStream.budget cap K bs ≤ streamAllowance C W H (K+1) S J := by
  unfold ContractionStream.budget
  apply stream_allowance_le
  · simpa using hn
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact batch_cost_le C W H K S cap b hc (h b hb)

#print axioms coordinate_frame_le
#print axioms term_length_le
#print axioms batch_length_le
#print axioms stream_length_le
#print axioms term_cost_le
#print axioms batch_cost_le
#print axioms stream_cost_le
end GIR.Complexity.BatchVolume
