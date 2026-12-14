import GIR.Foundations.BitWords
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

/-! Semantic finite model spaces, independent of any SAT syntax or counter.
These definitions and equivalences live solely on the proof side. -/
namespace GIR.ModelSpace

open GIR.RobustRetrieval
universe u v
variable {n : Nat}

/-- A common model type for any Boolean predicate. -/
abbrev Satisfying (α : Type u) (p : α → Bool) := { a : α // p a = true }

/-- The semantic assignment has exactly one Boolean for each ambient variable. -/
abbrev Assignment (n : Nat) := Fin n → Bool

/-- A word with the same intrinsic ambient dimension. -/
abbrev SizedWord (n : Nat) := { w : Mask // w.length = n }

def encodeAssignment (a : Assignment n) : Mask := List.ofFn a

def decodeAssignment (w : SizedWord n) : Assignment n :=
  fun j => w.val[j.val]'(by simpa only [w.property] using j.isLt)

/-- Constructive correspondence, independent of enumeration order. -/
def assignmentWordEquiv (n : Nat) : Assignment n ≃ SizedWord n where
  toFun a := ⟨encodeAssignment a, by simp [encodeAssignment]⟩
  invFun := decodeAssignment
  left_inv a := by
    funext j
    simp [decodeAssignment, encodeAssignment]
  right_inv w := by
    apply Subtype.ext
    apply List.ext_getElem (by simp [encodeAssignment, w.property])
    intro j hj hwj
    simp [encodeAssignment, decodeAssignment]

/-- Restrict an equivalence along predicates that it preserves. -/
def predicateEquiv {α : Type u} {β : Type v} (e : α ≃ β)
    (p : α → Bool) (q : β → Bool) (h : ∀ a, q (e a) = p a) :
    Satisfying α p ≃ Satisfying β q where
  toFun a := ⟨e a.val, (h a.val).trans a.property⟩
  invFun b := ⟨e.symm b.val, by
    rw [← h (e.symm b.val), e.apply_symm_apply]
    exact b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

/-- Restrict the assignment equivalence to any Boolean model predicate. -/
def modelWordEquiv (n : Nat) (p : Mask → Bool) :
    Satisfying (Assignment n) (fun a => p (encodeAssignment a)) ≃
      Satisfying (SizedWord n) (fun w => p w.val) :=
  predicateEquiv (assignmentWordEquiv n) _ _ (fun _ => rfl)

/-- A complete, disjoint Boolean partition is a constructive sum of
model spaces. No finite enumeration or choice is necessary. -/
def partitionEquiv {α : Type u} (p q r : α → Bool)
    (cover : ∀ a, p a = true ↔ q a = true ∨ r a = true)
    (disjoint : ∀ a, ¬ (q a = true ∧ r a = true)) :
    Satisfying α p ≃ Satisfying α q ⊕ Satisfying α r where
  toFun a :=
    if h : q a.val = true then .inl ⟨a.val, h⟩
    else .inr ⟨a.val, ((cover a.val).mp a.property).resolve_left h⟩
  invFun
    | .inl a => ⟨a.val, (cover a.val).mpr (.inl a.property)⟩
    | .inr b => ⟨b.val, (cover b.val).mpr (.inr b.property)⟩
  left_inv a := by
    dsimp only
    by_cases h : q a.val = true
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  right_inv p := by
    cases p with
    | inl a =>
      dsimp only
      simp only [dite_eq_left a.property]
    | inr b =>
      have h : ¬ q b.val = true := fun ha => disjoint b.val ⟨ha, b.property⟩
      dsimp only
      simp only [dite_eq_right h]

/-- A finite list interpreted as a type of its distinct elements. -/
abbrev Enumerated {α : Type u} [DecidableEq α] (xs : List α) :=
  ↥xs.toFinset

theorem enumerated_card {α : Type u} [DecidableEq α] (xs : List α)
    (h : xs.Nodup) : Fintype.card (Enumerated xs) = xs.length := by
  change Fintype.card ↥xs.toFinset = xs.length
  rw [Fintype.card_coe, List.toFinset_card_of_nodup h]

/-- Realize a full assignment space by any complete word enumeration. -/
def assignmentEnumerationEquiv (xs : List Mask)
    (hm : ∀ w, w ∈ xs ↔ w.length = n) :
    Assignment n ≃ Enumerated xs :=
  (assignmentWordEquiv n).trans
    { toFun := fun w => ⟨w.val, List.mem_toFinset.mpr ((hm _).mpr w.property)⟩
      invFun := fun w => ⟨w.val, (hm _).mp (List.mem_toFinset.mp w.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- Every complete word enumeration realizes the same intrinsic model
space, independently of its order or duplicate-freeness. -/
def wordEnumerationEquiv (xs : List Mask) (q : Mask → Bool)
    (hm : ∀ w, w ∈ xs ↔ w.length = n) :
    Satisfying (SizedWord n) (fun w => q w.val) ≃ Enumerated (xs.filter q) where
  toFun w :=
    ⟨w.val.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(hm _).mpr w.val.property, w.property⟩)⟩
  invFun w :=
    let h := List.mem_filter.mp (List.mem_toFinset.mp w.property)
    ⟨⟨w.val, (hm _).mp h.1⟩, h.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Indexed models and their complete executable enumeration represent
the same finite type of models. -/
def indexedEnumerationEquiv (xs : List Mask) (p : Assignment n → Bool)
    (q : Mask → Bool) (hm : ∀ w, w ∈ xs ↔ w.length = n)
    (heval : ∀ a, q (encodeAssignment a) = p a) :
    Satisfying (Assignment n) p ≃ Enumerated (xs.filter q) :=
  (predicateEquiv (assignmentWordEquiv n) p (fun w => q w.val) heval).trans
    (wordEnumerationEquiv xs q hm)

/-- Count a Boolean predicate by the cardinality of its model type. -/
theorem satisfying_card {α : Type u} [Fintype α] (p : α → Bool) :
    Fintype.card (Satisfying α p) =
      (Finset.univ.filter (fun a : α => p a = true)).card := by
  exact Fintype.card_of_subtype _ (fun a => by simp)

/-- Any complete, duplicate-free word enumeration computes the cardinality
of the intrinsic model type. -/
theorem indexedModelCard_eq_list (xs : List Mask) (p : Assignment n → Bool)
    (q : Mask → Bool) (hm : ∀ w, w ∈ xs ↔ w.length = n)
    (hn : xs.Nodup) (heval : ∀ a, q (encodeAssignment a) = p a) :
    Fintype.card (Satisfying (Assignment n) p) = (xs.filter q).length :=
  (Fintype.card_congr (indexedEnumerationEquiv xs p q hm heval)).trans
    (enumerated_card _ (List.Nodup.sublist List.filter_sublist hn))

/-- Compatibility with the finite-set counting specification. -/
theorem indexedCount_eq_list (xs : List Mask) (p : Assignment n → Bool)
    (q : Mask → Bool) (hm : ∀ w, w ∈ xs ↔ w.length = n)
    (hn : xs.Nodup) (heval : ∀ a, q (encodeAssignment a) = p a) :
    (Finset.univ.filter (fun a : Assignment n => p a = true)).card =
      (xs.filter q).length :=
  (satisfying_card p).symm.trans (indexedModelCard_eq_list xs p q hm hn heval)

#print axioms assignmentWordEquiv
#print axioms modelWordEquiv
#print axioms predicateEquiv
#print axioms partitionEquiv
#print axioms indexedEnumerationEquiv
#print axioms indexedModelCard_eq_list
#print axioms indexedCount_eq_list
end GIR.ModelSpace
