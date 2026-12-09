import GIR.Complexity.Machine.OccurrenceFormula

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (reverseRecords_budget)

/-! One coarse shared envelope for the measured numbering/row traversal.
B simultaneously bounds the ambient dimension and the last occurrence index.
The estimates intentionally do not optimize coefficients. -/
private theorem literalVisitCost_le {n B : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (hn : n ≤ B) (hi : i ≤ B) :
    literalVisitCost l i ≤ 100*(B+1) := by
  have hv := l.variable.isLt
  unfold literalVisitCost rawWord originalWord numberedWord
  simp only [Encoding.length_encodeNat, Encoding.literalCode]
  cases h : l.positive <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem rowCost_le {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hn : n ≤ B) (hi : i+ls.length ≤ B) :
    rowCost ls i ≤ (100*(B+1)+2)*ls.length+2 := by
  induction ls generalizing i with
  | nil => simp [rowCost]
  | cons l ls ih =>
    have h := literalVisitCost_le l i hn (by simp only [List.length_cons] at hi; omega)
    have ht := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    rw [rowCost,List.length_cons,Nat.mul_succ]
    omega

private theorem numberedWords_sizes {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hi : i+ls.length ≤ B) :
    (numberedWords ls i).length = ls.length ∧
    ∀ w ∈ numberedWords ls i, w.length ≤ 2*(B+1) := by
  induction ls generalizing i with
  | nil => simp [numberedWords]
  | cons l ls ih =>
    have hh := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    refine ⟨by simp only [numberedWords,List.length_cons,hh.1],?_⟩
    intro w hw
    simp only [numberedWords,List.mem_cons] at hw
    rcases hw with rfl | hw
    · unfold numberedWord
      rw [Encoding.length_encodeNat]
      cases h : l.positive <;> simp only [h,Bool.false_eq_true,if_false,if_true] <;>
        simp only [List.length_cons] at hi <;> omega
    · exact hh.2 w hw

private theorem sum_lengths_le (ws : List (List Bool)) (K : Nat)
    (h : ∀ w ∈ ws, w.length ≤ K) :
    (ws.map List.length).sum ≤ K*ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem formulaRowCost_le {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hn : n ≤ B) (hi : i+ls.length ≤ B) :
    formulaRowCost ls i ≤ 300*(B+1)*(ls.length+1) := by
  have hraw : (rawRow ls).length ≤ 1+(2*(2*(B+1))+2)*ls.length := by
    apply Encoding.length_encodeList_upper
    intro l hl
    unfold rawWord
    rw [Encoding.length_encodeNat]
    have h := Encoding.literalCode_lt l
    omega
  obtain ⟨hlen,hwords⟩ := numberedWords_sizes ls i hi
  have hnum : (numberedRow ls i).length ≤ 1+(2*(2*(B+1))+2)*ls.length := by
    unfold numberedRow
    have h := Encoding.length_encodeList_upper id (numberedWords ls i) (2*(B+1))
      (fun w hw => hwords w hw)
    rw [hlen] at h
    exact h
  have hsum := sum_lengths_le (numberedWords ls i) (2*(B+1)) hwords
  rw [hlen] at hsum
  have hrow := rowCost_le ls i hn hi
  have hbudget := reverseRecords_budget (numberedWords ls i).reverse
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse,hlen] at hbudget
  unfold formulaRowCost
  rw [hbudget]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

/-- The entire measured formula traversal is quadratic in a common bound
on ambient dimension, occurrences and rows. The starting index can be
nonzero, as required by the nested traversal contract. -/
theorem formulaCost_polynomial {n B : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (hn : n ≤ B) (hi : i+F.flatten.length ≤ B) :
    formulaCost F i ≤ 302*(B+1)*(F.flatten.length+F.length)+2 := by
  induction F generalizing i with
  | nil => simp [formulaCost]
  | cons row F ih =>
    simp only [List.flatten_cons,List.length_append] at hi
    have hr := formulaRowCost_le row i hn (by omega)
    have ht := ih (i+row.length) (by omega)
    have hsmall : 300*(B+1)*(row.length+1)+2 ≤ 302*(B+1)*(row.length+1) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
      omega
    simp only [formulaCost,List.flatten_cons,List.length_append,List.length_cons,
      Nat.mul_add]
    calc
      _ ≤ 302*(B+1)*(row.length+1)+(302*(B+1)*(F.flatten.length+F.length)+2) := by omega
      _ = _ := by ring

#print axioms formulaCost_polynomial

/-- The polynomial envelope bounds the very same execution witness. -/
theorem visitFormula_polynomial {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (v p z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) (B : Nat) (hn : n ≤ B) (hi : i+F.flatten.length ≤ B)
    :
    ∃ t z', t ≤ 302*(B+1)*(F.flatten.length+F.length)+2 ∧
      Eval visitFormula t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
          (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  obtain ⟨t,z',ht,he⟩ := visitFormula_eval F i v p z suffix orig rows
  exact ⟨t,z',ht.trans (formulaCost_polynomial F i hn hi),he⟩

#print axioms visitFormula_polynomial


/-- The actual numbered row records preserve row count and have a
common polynomial physical width, even for repeated or empty rows. -/
theorem numberedRows_sizes {n B : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (hi : i+F.flatten.length ≤ B) :
    (numberedRows F i).length = F.length ∧
      ∀ w ∈ numberedRows F i, w.length ≤ 1+(4*(B+1)+2)*B := by
  induction F generalizing i with
  | nil => simp [numberedRows]
  | cons row F ih =>
    simp only [List.flatten_cons,List.length_append] at hi
    obtain ⟨hn,hw⟩ := numberedWords_sizes row i (by omega : i+row.length ≤ B)
    obtain ⟨hr,hs⟩ := ih (i+row.length) (by omega)
    refine ⟨by simp [numberedRows,hr],?_⟩
    intro w hw'
    simp only [numberedRows,List.mem_cons] at hw'
    rcases hw' with rfl | hm
    · unfold numberedRow
      have hh := Encoding.length_encodeList_upper id (numberedWords row i)
        (2*(B+1)) (fun w h => hw w h)
      rw [hn] at hh
      have hcoef : 2*(2*(B+1))+2 = 4*(B+1)+2 := by omega
      rw [hcoef] at hh
      exact hh.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (by omega : row.length ≤ B)) 1)
    · exact hs w hm

/-- The serialized input dominates both row and literal counts. -/
theorem rawBody_counts_le {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    F.flatten.length + F.length ≤ (Encoding.encodeList rawRow F).length := by
  induction F with
  | nil => simp [Encoding.encodeList]
  | cons row F ih =>
    have hr := Encoding.length_encodeList_lower rawWord row
    rw [Encoding.length_encodeList_cons]
    simp only [List.flatten_cons,List.length_append,List.length_cons,rawRow]
    omega

#print axioms numberedRows_sizes
#print axioms rawBody_counts_le

end GIR.Complexity.OccurrenceProducer
