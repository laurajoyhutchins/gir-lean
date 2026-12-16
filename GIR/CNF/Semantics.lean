import GIR.CNF.Syntax
import GIR.Foundations.ModelSpace

/-! Finite CNF satisfaction and exhaustive reference model count. Independent of retrieval, reduction and the fast counter. -/
namespace GIR.CNF
open GIR.RobustRetrieval (words mem_words words_nodup)
open GIR.ModelSpace

/-- The literal truth value in the ordinary finite CNF semantics. -/
def satisfiesCNF (f : Formula) (x : Nat → Bool) : Bool :=
  f.all fun row => row.any fun l => x l.1 == l.2

def modelCount (n : Nat) (f : Formula) : Nat :=
  ((words n).filter fun w => f.all fun row => row.any fun l => w[l.1]! == l.2).length

/-- Evaluation depends only on the variables appearing in the formula. -/
theorem satisfiesCNF_congr (f : Formula) (x y : Nat → Bool)
    (h : ∀ v ∈ f.flatten.map Prod.fst, x v = y v) :
    satisfiesCNF f x = satisfiesCNF f y := by
  apply Bool.eq_iff_iff.mpr
  simp only [satisfiesCNF, List.all_eq_true, List.any_eq_true]
  constructor <;> intro hs row hr <;> obtain ⟨l, hl, ht⟩ := hs row hr
  · exact ⟨l, hl, by rwa [← h l.1 (List.mem_map.mpr
      ⟨l, List.mem_flatten.mpr ⟨row, hr, hl⟩, rfl⟩)]⟩
  · exact ⟨l, hl, by rwa [h l.1 (List.mem_map.mpr
      ⟨l, List.mem_flatten.mpr ⟨row, hr, hl⟩, rfl⟩)]⟩

/-- The intrinsic semantic model type of the reference count. Each
assignment has exactly the ambient number of Boolean coordinates. -/
abbrev Model (n : Nat) (f : Formula) :=
  Satisfying (Assignment n)
    (fun a => satisfiesCNF f (fun j => (encodeAssignment a)[j]!))

/-- The reference enumeration and the intrinsic model type agree. -/
def modelEnumerationEquiv (n : Nat) (f : Formula) :
    Model n f ≃ Enumerated ((words n).filter fun w =>
      satisfiesCNF f (fun j => w[j]!)) :=
  indexedEnumerationEquiv (words n) _ _ (mem_words n) (fun _ => rfl)

/-- The reference model count is cardinality, not an extra semantic
definition tied to a choice of enumeration order. -/
theorem modelCount_eq_card (n : Nat) (f : Formula) :
    modelCount n f = Fintype.card (Model n f) :=
  ((Fintype.card_congr (modelEnumerationEquiv n f)).trans
    (enumerated_card _ (List.Nodup.sublist List.filter_sublist (words_nodup n)))).symm

#print axioms satisfiesCNF_congr
#print axioms modelEnumerationEquiv
#print axioms modelCount_eq_card

end GIR.CNF
