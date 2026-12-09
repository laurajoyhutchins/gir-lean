import GIR.Complexity.Machine.ProducerSelectorArchive

/-! Account for the unfiltered source representation itself, before
the selected-row constructor runs. W bounds mask/address widths, N
bounds variable IDs plus one, C bounds encoded coordinate lengths,
B bounds slots per block. No preselected archive or counting oracle
is used. The repeated block/key records are explicitly charged. -/
namespace GIR.Complexity.ProducerSelectorSourceBounds
open OAI.Algorithms.SubexponentialSAT ProgramEncoding
open GIR.Geography GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerControl (radixWord)

def slotBound (W N : Nat) : Nat := 2*(W+N)+5
def blockBound (W N B : Nat) : Nat := 1+(2*slotBound W N+2)*B
def addressBound (W C : Nat) : Nat := 1+(2*C+2)*W
def labelsBound (W C : Nat) : Nat := 1+(2*addressBound W C+2)*2
def fieldsBound (W N B C : Nat) : Nat := W+blockBound W N B+labelsBound W C

theorem flatMap_width {α β : Type} (xs : List α) (f : α → List β)
    (m : Nat) (h : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,hx,ht]
    omega

theorem sum_flatMap_width {α β : Type} (xs : List α) (f : α → List β)
    (g : β → Nat) (m : Nat) (h : ∀ x ∈ xs, ((f x).map g).sum ≤ m) :
    ((xs.flatMap f).map g).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul]
    omega

theorem slot_length (s : Slot) (W N : Nat)
    (hw : s.mask.length ≤ W) (hj : s.edge.2 < N) :
    (ProducerSelectorBlock.payload s).length ≤ slotBound W N := by
  unfold ProducerSelectorBlock.payload slotBound
  rw [encodeRecords_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    radixWord,List.length_append,List.length_replicate,Nat.add_zero]
  omega

theorem block_length (b : List Slot) (W N B : Nat)
    (hb : b.length ≤ B)
    (hs : ∀ s ∈ b, s.mask.length ≤ W ∧ s.edge.2 < N) :
    (ProducerSelectorBlock.source b).length ≤ blockBound W N B := by
  unfold ProducerSelectorBlock.source blockBound
  have hl : ∀ bits ∈ b.reverse.map ProducerSelectorBlock.payload, bits.length ≤ slotBound W N := by
    intro bits h
    obtain ⟨s,hmem,rfl⟩ := List.mem_map.mp h
    have h' := hs s (List.mem_reverse.mp hmem)
    exact slot_length s W N h'.1 h'.2
  have h := encodeRecords_length_le _ _ hl
  simp only [List.length_map,List.length_reverse] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) 1)

theorem address_length (a : List Nat) (W C : Nat)
    (ha : a.length ≤ W) (hc : ∀ x ∈ a, (binaryNat x).length ≤ C) :
    (encodeRecords (a.map binaryNat)).length ≤ addressBound W C := by
  have h := encodeRecords_length_le (a.map binaryNat) C (by
    intro bits h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact hc x hx)
  simp only [List.length_map] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) 1)

def SlotBounded (W N C : Nat) (s : Slot) : Prop :=
  s.mask.length ≤ W ∧ s.edge.2 < N ∧
    s.labels.1.length ≤ W ∧ s.labels.2.length ≤ W ∧
    (∀ x ∈ s.labels.1, (binaryNat x).length ≤ C) ∧
    (∀ x ∈ s.labels.2, (binaryNat x).length ≤ C)

theorem labels_length (b : List Slot) (W N C : Nat)
    (hs : ∀ s ∈ b, SlotBounded W N C s) :
    (encodeRecords (ProducerSelectorArchive.labelRows b)).length ≤ labelsBound W C := by
  cases b with
  | nil =>
    change (encodeRecords []).length ≤ _
    rw [encodeRecords_length]
    simp [labelsBound]
  | cons s ss =>
    obtain ⟨_,_,hl,hr,hcl,hcr⟩ := hs s (by simp)
    have hleft := address_length s.labels.1 W C hl hcl
    have hright := address_length s.labels.2 W C hr hcr
    unfold ProducerSelectorArchive.labelRows
    simp only [List.head?_cons]
    have h := encodeRecords_length_le
      [encodeRecords (s.labels.2.map binaryNat),encodeRecords (s.labels.1.map binaryNat)]
      (addressBound W C) (by
        intro bits h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl|rfl
        · exact hright
        · exact hleft)
    exact h

theorem fields_sum (b : List Slot) (u : Mask) (W N B C : Nat)
    (hu : u.length ≤ W) (hb : b.length ≤ B) (hs : ∀ s ∈ b, SlotBounded W N C s) :
    ((ProducerSelectorArchive.fields b u).map List.length).sum ≤ fieldsBound W N B C := by
  have hblock := block_length b W N B hb (fun s h => ⟨(hs s h).1,(hs s h).2.1⟩)
  have hlabel := labels_length b W N C hs
  unfold ProducerSelectorArchive.fields fieldsBound
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

/-- Explicit size of the immutable source at convergence stack 56.
M = |blocks|*|keys|. Thus this also bounds the physical source replay
and final clearing cost without requiring a separate size certificate. -/
theorem source_length (p : Prepared) (W N B C : Nat)
    (hk : ∀ u ∈ p.keys, u.length ≤ W)
    (hb : ∀ b ∈ p.blocks, b.length ≤ B)
    (hs : ∀ b ∈ p.blocks, ∀ s ∈ b, SlotBounded W N C s) :
    (ProducerSelectorArchive.source p).length ≤
      2*((p.blocks.length*p.keys.length)*fieldsBound W N B C)+
        6*(p.blocks.length*p.keys.length)+1 := by
  let rs := ProducerSelectorArchive.inputs p
  let fields := fun (bu : List Slot × Mask) => ProducerSelectorArchive.fields bu.1 bu.2
  have hfields : ∀ bu ∈ rs, ((fields bu).map List.length).sum ≤ fieldsBound W N B C := by
    intro bu h
    obtain ⟨b,hb',hrest⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hrest
    exact fields_sum b u W N B C (hk u hu) (hb b hb') (hs b hb')
  have hsum := sum_flatMap_width rs fields List.length (fieldsBound W N B C) hfields
  have hlen := flatMap_width rs fields 3 (fun bu _ => rfl)
  have hcount : rs.length = p.blocks.length*p.keys.length := ProducerSelectorArchive.input_length p
  change (encodeRecords (rs.flatMap fields)).length ≤ _
  rw [encodeRecords_length,hlen,hcount] 
  rw [hcount] at hsum
  omega

#print axioms flatMap_width
#print axioms sum_flatMap_width
#print axioms source_length
end GIR.Complexity.ProducerSelectorSourceBounds
