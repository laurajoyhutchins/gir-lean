import GIR.Complexity.Machine.ProducerAssignmentGuardExecution

/-! Uniform polynomial envelope for the actual physical selector and
check representation. N bounds variable IDs, B bounds occupied slots
per block, D bounds advice digits. The proof-side finite maximum is
not computed by the machine. -/
namespace GIR.Complexity.ProducerLocalCheckResources
open OAI.Algorithms.SubexponentialSAT ProgramEncoding
open ProducerControl ProducerLocalCheckSpec ProducerLocalCheckLoop

theorem foldMax_le (xs : List Nat) (z B : Nat) (hz : z ≤ B)
    (h : ∀ a ∈ xs, a ≤ B) : xs.foldl max z ≤ B := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    apply ih (max z x) (Nat.max_le.mpr ⟨hz,h x (by simp)⟩)
    intro a ha
    exact h a (by simp [ha])

theorem sum_map_le_length_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem radixLengthSum_le (ids : List Nat) (N : Nat) (h : ∀ j ∈ ids, j < N) :
    (ids.map fun j => j+1).sum ≤ ids.length*N := by
  apply sum_map_le_length_mul
  intro j hj
  have := h j hj
  omega

theorem encodedLength_bound (ids : List Nat) (N B : Nat) (h : ∀ j ∈ ids, j < N)
    (hb : ids.length ≤ B) :
    2*(ids.map fun j => j+1).sum+2*ids.length+1 ≤ 2*(N+1)*B+1 := by
  have hs := radixLengthSum_le ids N h
  have hm := Nat.mul_le_mul_left (N+1) hb
  have he : ids.length*(N+1) = ids.length*N+ids.length := by rw [Nat.mul_add]; simp
  rw [Nat.mul_comm (N+1) ids.length, he] at hm
  rw [Nat.mul_assoc]
  omega

theorem selector_length_le (ids : List Nat) (N B : Nat) (h : ∀ j ∈ ids, j < N)
    (hb : ids.length ≤ B) :
    (encodeRecords (ids.map radixWord)).length ≤ 2*(N+1)*B+1 := by
  rw [encodeRecords_length,List.length_map,List.map_map]
  have hmap : (ids.map (List.length ∘ radixWord)) = (ids.map fun j => j+1) := by
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def,radixWord]
  rw [hmap]
  exact encodedLength_bound ids N B h hb

theorem rowSize_bound (L R N B : Nat) (hl : L ≤ 2*(N+1)*B+1) (hr : R ≤ 2*(N+1)*B+1) :
    2*(2+L+R)+6 ≤ 8*((N+1)*B)+14 := by
  rw [Nat.mul_assoc] at hl hr
  omega

def RowBound (N B : Nat) (r : CheckRow) : Prop :=
  r.leftIds.length ≤ B ∧ r.rightIds.length ≤ B ∧
  (∀ j ∈ r.leftIds, j < N) ∧ (∀ j ∈ r.rightIds, j < N)

theorem archive_length_le (rs : List CheckRow) (N B : Nat)
    (valid : ∀ r ∈ rs, RowBound N B r) :
    (ProducerLocalCheckLoop.archive rs).length ≤ rs.length*(8*((N+1)*B)+14)+1 := by
  induction rs with
  | nil => simp [ProducerLocalCheckLoop.archive,Encoding.encodeList]
  | cons r rs ih =>
    obtain ⟨hl,hr,vl,vr⟩ := valid r (by simp)
    have hL := selector_length_le r.leftIds N B vl hl
    have hR := selector_length_le r.rightIds N B vr hr
    have hrow := rowSize_bound _ _ N B hL hR
    have ht := ih (fun q hq => valid q (by simp [hq]))
    have ht' : (encodeRecords (rs.flatMap CheckRow.fields)).length ≤
        rs.length*(8*((N+1)*B)+14)+1 := ht
    rw [encodeRecords_length] at ht'
    unfold ProducerLocalCheckLoop.archive
    rw [encodeRecords_length]
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_append,
      CheckRow.fields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      Nat.succ_mul]
    omega

theorem tallyCost_le (xs : List Bool) (ids : List Nat) (B : Nat)
    (hv : ∀ j ∈ ids, j < xs.length) (hb : ids.length ≤ B) :
    ProducerLocalCheckPair.tallyCost xs ids ≤ 4+B*(26*xs.length+37) := by
  have budget_le (js : List Nat) (hj : ∀ j ∈ js, j < xs.length) :
      RecordPrograms.budget (ProducerLocalCheckTally.callbackCost xs) (js.map radixWord) ≤
        js.length*(26*xs.length+37) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have hidx := hj j (by simp)
      have ht := ih (fun i hi => hj i (by simp [hi]))
      have hlen : (radixWord j).length = j+1 := by simp [radixWord]
      simp only [List.map_cons,RecordPrograms.budget,ProducerLocalCheckTally.callbackCost,
        hlen,List.length_cons,Nat.succ_mul]
      omega
  have h := budget_le ids hv
  have hm := Nat.mul_le_mul_right (26*xs.length+37) hb
  unfold ProducerLocalCheckPair.tallyCost
  omega

def rowEnvelope (N B D : Nat) : Nat :=
  let A := 2*(N+1)*B+1
  let T := 4+B*(26*N+37)
  19+2*(9*A+8)+2*(3*D+5)+
    (7*D+5+2*T+20*(B+D+1)+1+20*(2*D+B+1)+1+6)+1+2*(2*D+3)+1

theorem rowEnvelope_bound (N B D L R tL tR l r e g : Nat)
    (hl : L ≤ 2*(N+1)*B+1) (hr : R ≤ 2*(N+1)*B+1)
    (htl : tL ≤ 4+B*(26*N+37)) (htr : tR ≤ 4+B*(26*N+37))
    (hcl : l ≤ B) (hcr : r ≤ B) (he : e ≤ D) (hg : g ≤ D) :
    19+(9*L+8)+(9*R+8)+(3*e+5)+(3*g+5)+
      (7*g+5+tL+tR+20*(l+g+1)+1+20*(g+r+e+1)+1+6)+1+
      (2*g+3)+(2*e+3)+1 ≤ rowEnvelope N B D := by
  dsimp [rowEnvelope]
  omega

theorem rowCost_le (xs : List Bool) (r : CheckRow) (B D e g : Nat)
    (h : RowBound xs.length B r) (he : e ≤ D) (hg : g ≤ D) :
    rowCost xs r e g ≤ rowEnvelope xs.length B D := by
  obtain ⟨hl,hr,vl,vr⟩ := h
  unfold rowCost ProducerLocalCheckPair.allowance
  apply rowEnvelope_bound
  · exact selector_length_le r.leftIds xs.length B vl hl
  · exact selector_length_le r.rightIds xs.length B vr hr
  · exact tallyCost_le xs r.leftIds B vl hl
  · exact tallyCost_le xs r.rightIds B vr hr
  · exact Nat.le_trans List.countP_le_length hl
  · exact Nat.le_trans List.countP_le_length hr
  · exact he
  · exact hg

theorem finiteRowBudget_le (xs : List Bool) (rs : List CheckRow) (es gs : List Nat)
    (B D : Nat) (h : ∀ r ∈ rs, RowBound xs.length B r)
    (he : ∀ e ∈ es, e ≤ D) (hg : ∀ g ∈ gs, g ≤ D) :
    finiteRowBudget xs rs es gs ≤ rowEnvelope xs.length B D := by
  unfold finiteRowBudget
  apply foldMax_le _ _ _ (Nat.zero_le _)
  intro a ha
  obtain ⟨r,hr,hrest⟩ := List.mem_flatMap.mp ha
  obtain ⟨e,hee,hrest'⟩ := List.mem_flatMap.mp hrest
  obtain ⟨g,hgg,rfl⟩ := List.mem_map.mp hrest'
  exact rowCost_le xs r B D e g (h r hr) (he e hee) (hg g hgg)

#print axioms archive_length_le
#print axioms rowEnvelope_bound
#print axioms finiteRowBudget_le
end GIR.Complexity.ProducerLocalCheckResources
