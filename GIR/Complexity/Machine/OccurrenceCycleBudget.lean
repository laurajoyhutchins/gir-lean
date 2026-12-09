import GIR.Complexity.Machine.OccurrenceReductionFinish

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

theorem edgeWord_length (a b : List Bool) :
    (edgeWord a b).length = 2*a.length+2*b.length+7 := by
  unfold edgeWord
  rw [Encoding.length_encodeList_cons,Encoding.length_encodeList_cons]
  simp only [id_eq,List.length_cons,Encoding.encodeList,List.length_singleton,List.length_nil]
  omega

theorem pathEdges_sizes (a : List Bool) (ws : List (List Bool)) (W : Nat)
    (ha : a.length ≤ W) (hw : ∀ w ∈ ws, w.length ≤ W) :
    (pathEdges a ws).length = ws.length ∧
      ∀ w ∈ pathEdges a ws, w.length ≤ 4*W+7 := by
  induction ws generalizing a with
  | nil => simp [pathEdges]
  | cons b ws ih =>
    have hb := hw b (by simp)
    obtain ⟨hl,hs⟩ := ih b hb (fun w h => hw w (by simp [h]))
    refine ⟨by simp [pathEdges,hl],?_⟩
    intro w h
    simp only [pathEdges,List.mem_cons] at h
    rcases h with rfl | h
    · rw [edgeWord_length]; omega
    · exact hs w h

theorem cycleWords_sizes (ws : List (List Bool)) (W : Nat)
    (hw : ∀ w ∈ ws, w.length ≤ W) :
    (cycleWords ws).length ≤ ws.length ∧
      ∀ w ∈ cycleWords ws, w.length ≤ 4*W+7 := by
  cases ws with
  | nil => simp [cycleWords]
  | cons a ws =>
    cases ws with
    | nil => simp [cycleWords]
    | cons b ws =>
      have ha := hw a (by simp)
      obtain ⟨hl,hs⟩ := pathEdges_sizes a (b::ws) W ha (fun w h => hw w (by simp [h]))
      refine ⟨by simp [cycleWords,hl],?_⟩
      intro w h
      simp only [cycleWords,List.mem_append,List.mem_singleton] at h
      rcases h with h | rfl
      · exact hs w h
      · rw [edgeWord_length]
        have he := hw (pathEnd a (b::ws)) (pathEnd_mem a (b::ws))
        omega

theorem variableCycles_sizes (words : List (List Bool)) (j k B : Nat)
    (hl : words.length ≤ B) :
    (variableCycles words j k).length ≤ k*words.length ∧
      ∀ w ∈ variableCycles words j k, w.length ≤ 8*B+11 := by
  induction k generalizing j with
  | zero => simp [variableCycles]
  | succ k ih =>
    obtain ⟨hg,hw⟩ := groupWords_sizes (Encoding.encodeNat j) words 0 B (by omega)
    obtain ⟨hc,hcword⟩ := cycleWords_sizes _ (2*B+1) hw
    obtain ⟨ht,htword⟩ := ih (j+1)
    refine ⟨?_,?_⟩
    · simp only [variableCycles,List.length_append,Nat.succ_mul]
      omega
    · intro w h
      simp only [variableCycles,List.mem_append] at h
      rcases h with h|h
      · have := hcword w h; omega
      · exact htword w h

/-- A single conservative polynomial bounds the final reversal even
without exploiting disjointness of the groups. The degree-four
estimate is intentionally loose; no optimized constants are needed
for the subexponential theorem. -/
theorem finalReversal_polynomial {n B : Nat}
    (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) (hn : n ≤ B)
    (hsize : F.flatten.length+F.length ≤ B) :
    4+RecordPrograms.budget (fun bits => 5*bits.length+12)
      (numberedRows F 0++variableCycles (originalRecords F) 0 n).reverse
      ≤ 300*(B+1)^4 := by
  let X := B+1
  let rows := numberedRows F 0
  let cycles := variableCycles (originalRecords F) 0 n
  obtain ⟨hr,hrw⟩ := OccurrenceProducer.numberedRows_sizes F 0 (by omega : 0+F.flatten.length ≤ B)
  obtain ⟨ho,how⟩ := originalRecords_sizes F hn
  obtain ⟨hc,hcw⟩ := variableCycles_sizes (originalRecords F) 0 n B (by omega)
  have hlc : cycles.length ≤ B*B := by
    exact hc.trans (Nat.mul_le_mul hn (by omega))
  have hlr : rows.length ≤ B := by dsimp [rows]; omega
  have hl : (rows++cycles).length ≤ X^2 := by
    simp only [List.length_append]
    dsimp [X]
    nlinarith
  have hrow : 1+(4*(B+1)+2)*B ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hcycle : 8*B+11 ≤ 20*X^2 := by dsimp [X]; nlinarith
  have hw : ∀ w ∈ (rows++cycles).reverse, w.length ≤ 20*X^2 := by
    intro w h
    have hm : w ∈ rows++cycles := List.mem_reverse.mp h
    rcases List.mem_append.mp hm with h|h
    · exact (hrw w h).trans hrow
    · exact (hcw w h).trans hcycle
  have hrev := reverseCost_le (rows++cycles).reverse (20*X^2) hw
  rw [List.length_reverse] at hrev
  have hmul := Nat.mul_le_mul_left (11*(20*X^2)+19) hl
  have hpow : 4+(11*(20*X^2)+19)*X^2 ≤ 300*X^4 := by
    have hx : 1 ≤ X := by dsimp [X]; omega
    have hx2 : 1 ≤ X^2 := by exact Nat.one_le_pow _ _ (by omega)
    have hsq : X^2 ≤ X^4 := Nat.pow_le_pow_right (by omega : 0 < X) (by decide)
    have h1 : 1 ≤ X^4 := hx2.trans hsq
    have he : (11*(20*X^2)+19)*X^2 = 220*X^4+19*X^2 := by
      rw [Nat.add_mul, ← Nat.mul_assoc]
      change (220*X^2)*X^2+19*X^2 = _
      rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [he]
    omega
  exact hrev.trans ((Nat.add_le_add_left hmul 4).trans hpow)

end GIR.Complexity.OccurrenceReductionMachine
