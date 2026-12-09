import GIR.Complexity.Machine.MeasuredInsertion

/-! Scalar resource allowance for the actual insertion. The size of the
encoded accumulator is bounded by its admitted number of records and
their individual widths. No cost for a semantic search is assumed. -/
namespace GIR.Complexity.InsertionResources
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open scoped BigOperators
open InsertionCoefficientRouting (Data)
open InsertionRecordIterator (records search)

theorem search_bounds (k : Exponent) (rev p : Poly) :
    (search k rev p).1.length ≤ rev.length+p.length ∧
    (∀ t ∈ (search k rev p).1, t ∈ rev ∨ t ∈ p) ∧
    (∀ v rest, (search k rev p).2 = some (v,rest) → (k,v) ∈ p) := by
  induction p generalizing rev with
  | nil => simp [search]
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : k = f
    · subst f
      simp [search]
      intros a b hab
      exact Or.inl hab
    · have ⟨hlen,hm,hv⟩ := ih ((f,v)::rev)
      simp only [search,h,ite_false]
      refine ⟨by simp only [List.length_cons] at hlen ⊢; omega,?_,?_⟩
      · intro t ht
        rcases hm t ht with h' | h'
        · rcases List.mem_cons.mp h' with rfl | hr
          · exact Or.inr (by simp)
          · exact Or.inl hr
        · exact Or.inr (List.mem_cons_of_mem _ h')
      · intro z rest hz
        exact List.mem_cons_of_mem _ (hv z rest hz)

theorem records_width (p : Poly) (L : Nat)
    (hp : ∀ t ∈ p, (termWords binaryNat t).payload.length ≤ L) :
    (encodeRecords (records p)).length ≤ 1+(2*L+2)*p.length := by
  have h := encodeRecords_length_le (records p) L (by
    intro bits hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact hp t ht)
  simpa [records] using h

theorem scanBudget_le (k : Exponent) (H L K : Nat) (ws : List (List Bool))
    (hw : ∀ w ∈ ws, w.length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload k).length ≤ K) :
    RecordPrograms.budget (InsertionRecordIterator.cost k H) ws ≤
      (6*L+60*(L+K+H+1)+27)*ws.length := by
  induction ws with
  | nil => simp [RecordPrograms.budget]
  | cons w ws ih =>
    have h := hw w (by simp)
    have ht := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    rw [RecordPrograms.budget,List.length_cons,Nat.mul_succ]
    change 6*w.length + (60*(w.length+(InsertionKeyMachine.keyPayload k).length+H+1)+20)+7+
      RecordPrograms.budget (InsertionRecordIterator.cost k H) ws ≤ _
    omega

def recordWidth (L N : Nat) : Nat := 1+(2*L+2)*N

def workAllowance (H L K N : Nat) : Nat :=
  7+(6*L+60*(L+K+H+1)+27)*N+
    (100*(2*H+1)^2+134*(2*H+1)+63)+
    10*K+15*(H+1)+8*(2*(H+1)+2+K)+46+
    10*recordWidth L N

theorem workBudget_le (k : Exponent) (c : Int) (C L K N : Nat) (p : Poly)
    (hc : c.natAbs ≤ 2^C)
    (hp : ∀ t ∈ p, t.2.natAbs ≤ 2^C)
    (hL : ∀ t ∈ p, (termWords binaryNat t).payload.length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload k).length ≤ K)
    (hN : p.length ≤ N) :
    MeasuredInsertion.workBudget k c (C+1) p ≤ workAllowance (C+1) L K N := by
  let result := search k [] p
  let v := InsertionFinish.oldValue result.2
  let H := C+1
  have ⟨hlen,hm,hhit⟩ := search_bounds k [] p
  have hv : v.natAbs ≤ 2^C := by
    cases he : result.2 with
    | none => simp [v,InsertionFinish.oldValue,he]
    | some pair =>
      rcases pair with ⟨z,rest⟩
      have hz := hp (k,z) (hhit z rest he)
      simpa [v,InsertionFinish.oldValue,he] using hz
  have hcm := binaryNat_length_le hc
  have hvm := binaryNat_length_le hv
  have hsum : (c+v).natAbs ≤ 2^(C+1) := by
    have h := Int.natAbs_add_le c v
    rw [Nat.pow_succ]
    omega
  have hsm := binaryNat_length_le hsum
  have hwidth : (termWords binaryNat (k,c+v)).payload.length ≤ 2*(H+1)+2+K := by
    change (decide (c+v < 0) :: (Encoding.frame (binaryNat (c+v).natAbs) ++
      InsertionKeyMachine.keyPayload k)).length ≤ _
    simp only [List.length_cons,List.length_append,Encoding.length_frame]
    dsimp [H]
    omega
  have hrevlen : result.1.length ≤ N := by
    change (search k [] p).1.length ≤ N
    simp only [List.length_nil,Nat.zero_add] at hlen
    exact hlen.trans hN
  have hrev := records_width result.1 L (by
    intro t ht
    rcases hm t ht with h | h
    · simp at h
    · exact hL t h)
  have hrev' : (encodeRecords (records result.1)).length ≤ recordWidth L N := by
    have hh := Nat.mul_le_mul_left (2*L+2) hrevlen
    unfold recordWidth
    omega
  have hscan := scanBudget_le k H L K (records p) (by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact hL t ht) hk
  have hslen : (records p).length = p.length := by simp [records]
  rw [hslen] at hscan
  have hscan' := Nat.mul_le_mul_left (6*L+60*(L+K+H+1)+27) hN
  have hbits : (binaryNat c.natAbs).length+(binaryNat v.natAbs).length+1 ≤ 2*H+1 := by
    dsimp [H]; omega
  have hsq := Nat.pow_le_pow_left hbits 2
  change 7+RecordPrograms.budget (InsertionRecordIterator.cost k H) (records p)+
    InsertionFinish.finishBudget k c result.1 result.2 ≤ workAllowance H L K N
  unfold InsertionFinish.finishBudget InsertionFinish.replacementBudget InsertionFinish.addBudget
  change 7+RecordPrograms.budget (InsertionRecordIterator.cost k H) (records p)+
    (100*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length+1)^2+
      134*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length+1)+63+
      (10*(InsertionKeyMachine.keyPayload k).length+15*(binaryNat (c+v).natAbs).length+
        3*(termWords binaryNat (k,c+v)).payload.length+29)+
      10*(encodeRecords (records result.1)).length+
      5*(termWords binaryNat (k,c+v)).payload.length+17) ≤ _
  unfold workAllowance
  have hsm' : (binaryNat (c+v).natAbs).length ≤ H+1 := hsm
  omega

/-- A deliberately loose uniform bound on all initial physical storage.
No other stack is populated in the reusable insertion invariant. -/
def timeAllowance (H L K N : Nat) : Nat :=
  48*(recordWidth L N+K+H+1)+3*workAllowance H L K N+75

theorem inputVolume_le (k : Exponent) (c : Int) (p : Poly) (d : Data) (L K H : Nat)
    (hd : MeasuredInsertion.ready k c p d)
    (hp : (encodeRecords (records p)).length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload k).length ≤ K)
    (hc : (binaryNat c.natAbs).length ≤ H) :
    stackBits d.stacks ≤ 24*(L+K+H+1) := by
  rcases hd with ⟨h0,h7,h12,_,h10,hempty⟩
  have h (i : Fin 24) : (d.stacks i).length ≤ L+K+H+1 := by
    by_cases hi : i = 0
    · subst i; rw [h0]; omega
    by_cases hj : i = 7
    · subst i; rw [h7,List.length_reverse]; omega
    by_cases hq : i = 10
    · subst i; rw [h10]; simp
    by_cases hr : i = 12
    · subst i; rw [h12]; omega
    rw [hempty i hi hj hq hr]; simp
  unfold stackBits
  calc
    _ ≤ ∑ _i : Fin 24, (L+K+H+1) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem bounded_command_eval (k : Exponent) (c : Int) (C L K N : Nat)
    (p : Poly) (d : Data)
    (hd : MeasuredInsertion.ready k c p d)
    (hc : c.natAbs ≤ 2^C)
    (hp : ∀ t ∈ p, t.2.natAbs ≤ 2^C)
    (hL : ∀ t ∈ p, (termWords binaryNat t).payload.length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload k).length ≤ K)
    (hN : p.length ≤ N) :
    ∃ t e, Eval MeasuredInsertion.command t d e ∧
      t ≤ timeAllowance (C+1) L K N ∧
      e.stacks 0 = encodeRecords (records (insertTerm k c p)) ∧
      e.stacks 10 = [false] ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 10 → e.stacks i = []) := by
  have hp' : ∀ t ∈ p, (termWords binaryNat t).magnitude.length ≤ C+1 :=
    fun t ht => binaryNat_length_le (hp t ht)
  obtain ⟨t,e,he,ht,h0,h10,hempty⟩ :=
    MeasuredInsertion.command_eval k c (C+1) p d hd hp'
  have hw := workBudget_le k c C L K N p hc hp hL hk hN
  have hr := records_width p L hL
  have hn := Nat.mul_le_mul_left (2*L+2) hN
  have hr' : (encodeRecords (records p)).length ≤ recordWidth L N := by
    unfold recordWidth; omega
  have hv := inputVolume_le k c p d (recordWidth L N) K (C+1) hd hr' hk (binaryNat_length_le hc)
  refine ⟨t,e,he,?_,h0,h10,hempty⟩
  unfold timeAllowance
  omega

#print axioms search_bounds
#print axioms records_width
#print axioms scanBudget_le
#print axioms workBudget_le
#print axioms inputVolume_le
#print axioms bounded_command_eval
end GIR.Complexity.InsertionResources
