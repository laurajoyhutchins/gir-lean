import OAI.Algorithms.SubexponentialSAT.Encoding
import OAI.Algorithms.SubexponentialSAT.ExecCNF
namespace OAI.Algorithms
namespace SubexponentialSAT.ExecQuantitativeSparsify

open SAT

variable {n : ℕ}

abbrev Formula (n : ℕ) := ExecCNF.Formula (Literal (Fin n))

/-- The fixed syntactic order on the literals of a clause. -/
def literalList (C : Clause (Fin n)) : List (Literal (Fin n)) :=
  let r := fun a b : Literal (Fin n) => Encoding.literalCode a ≤ Encoding.literalCode b
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.literalCode_injective (le_antisymm h h')⟩
  C.sort r

/-- The fixed syntactic order on clauses, independent of their truth values. -/
def orderedClauses (F : CNF (Fin n)) : List (Clause (Fin n)) :=
  let r := fun C D : Clause (Fin n) => Encoding.clauseNumbers C ≤ Encoding.clauseNumbers D
  letI : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.clauseNumbers_injective (le_antisymm h h')⟩
  F.sort r

/-- A concrete list representation of the typed input formula. -/
def formulaList (F : CNF (Fin n)) : Formula n :=
  (orderedClauses F).map literalList

theorem literalList_codes (C : Clause (Fin n)) :
    (literalList C).map Encoding.literalCode = Encoding.clauseNumbers C := by
  let r := fun a b : Literal (Fin n) => Encoding.literalCode a ≤ Encoding.literalCode b
  let _ : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.literalCode_injective (le_antisymm h h')⟩
  unfold literalList Encoding.clauseNumbers
  let e : Literal (Fin n) ↪ ℕ := ⟨Encoding.literalCode, Encoding.literalCode_injective⟩
  have he : C.map e = C.image Encoding.literalCode := Finset.map_eq_image e C
  rw [← he]
  change (C.val.sort _).map Encoding.literalCode = (C.val.map Encoding.literalCode).sort _
  apply Multiset.map_sort
  intro a ha b hb
  rfl

theorem orderedClauses_codes (F : CNF (Fin n)) :
    (orderedClauses F).map Encoding.clauseNumbers = Encoding.cnfNumbers F := by
  let r := fun C D : Clause (Fin n) => Encoding.clauseNumbers C ≤ Encoding.clauseNumbers D
  let _ : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : Std.Antisymm r :=
    ⟨fun _ _ h h' => Encoding.clauseNumbers_injective (le_antisymm h h')⟩
  unfold orderedClauses Encoding.cnfNumbers
  let e : Clause (Fin n) ↪ List ℕ :=
    ⟨Encoding.clauseNumbers, Encoding.clauseNumbers_injective⟩
  have he : F.map e = F.image Encoding.clauseNumbers := Finset.map_eq_image e F
  rw [← he]
  change (F.val.sort _).map Encoding.clauseNumbers = (F.val.map Encoding.clauseNumbers).sort _
  apply Multiset.map_sort
  intro a ha b hb
  rfl

/-- The numerical payload of the executable input is exactly the canonical
payload specified by `Encoding`, including both sorting conventions. -/
theorem formulaList_codes (F : CNF (Fin n)) :
    (formulaList F).map (List.map Encoding.literalCode) = Encoding.cnfNumbers F := by
  simp only [formulaList, List.map_map, Function.comp_def, literalList_codes]
  exact orderedClauses_codes F

def encodeRawFormula (F : Formula n) : List Bool :=
  Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
    (F.map (List.map Encoding.literalCode))

theorem encode_formulaList (F : CNF (Fin n)) :
    encodeRawFormula (formulaList F) = Encoding.encodeCNFBody F := by
  rw [encodeRawFormula, formulaList_codes]
  rfl

theorem encodeCNF_formulaList (F : CNF (Fin n)) :
    Encoding.encodeNat n ++ encodeRawFormula (formulaList F) = Encoding.encodeCNF F := by
  rw [encode_formulaList]
  rfl

/-- The actual unary literal representation is bounded by the ambient variable
count; literal comparisons are not treated as constant-size operations. -/
theorem encodedLiteral_length_le (l : Literal (Fin n)) :
    (Encoding.encodeNat (Encoding.literalCode l)).length ≤ 2 * n + 1 := by
  rw [Encoding.length_encodeNat]
  have := Encoding.literalCode_lt l
  omega

theorem encodeRawClause_length_le (C : List (Literal (Fin n))) :
    (Encoding.encodeList Encoding.encodeNat (C.map Encoding.literalCode)).length ≤
      1 + (4 * n + 4) * C.length := by
  have h := Encoding.length_encodeList_upper Encoding.encodeNat
    (C.map Encoding.literalCode) (2 * n + 1) (by
      intro a ha
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      exact encodedLiteral_length_le l)
  simpa only [List.length_map, show 2 * (2 * n + 1) + 2 = 4 * n + 4 by omega] using h

@[simp] theorem literalList_set (C : Clause (Fin n)) :
    ExecCNF.clauseSet (literalList C) = C := by
  simp [ExecCNF.clauseSet, literalList]

@[simp] theorem literalList_length (C : Clause (Fin n)) :
    (literalList C).length = C.card := by simp [literalList]

@[simp] theorem mem_orderedClauses (F : CNF (Fin n)) (C : Clause (Fin n)) :
    C ∈ orderedClauses F ↔ C ∈ F := by simp [orderedClauses]

@[simp] theorem formulaList_set (F : CNF (Fin n)) :
    ExecCNF.formulaSet (formulaList F) = F := by
  ext C
  simp [ExecCNF.mem_formulaSet, formulaList]

@[simp] theorem formulaList_length (F : CNF (Fin n)) :
    (formulaList F).length = F.card := by simp [formulaList, orderedClauses]

end SubexponentialSAT.ExecQuantitativeSparsify

end OAI.Algorithms
