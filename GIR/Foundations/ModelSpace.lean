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

/-- Restrict the assignment equivalence to any Boolean model predicate. -/
def modelWordEquiv (n : Nat) (p : Mask → Bool) :
    { a : Assignment n // p (encodeAssignment a) = true } ≃
      { w : SizedWord n // p w.val = true } where
  toFun a := ⟨assignmentWordEquiv n a.val, a.property⟩
  invFun w := ⟨(assignmentWordEquiv n).symm w.val, by
    have h := congrArg Subtype.val ((assignmentWordEquiv n).apply_symm_apply w.val)
    change encodeAssignment ((assignmentWordEquiv n).symm w.val) = w.val.val at h
    rw [h]
    exact w.property⟩
  left_inv a := Subtype.ext ((assignmentWordEquiv n).symm_apply_apply a.val)
  right_inv w := Subtype.ext ((assignmentWordEquiv n).apply_symm_apply w.val)

/-- Restrict an equivalence along predicates that it preserves. -/
def predicateEquiv {α : Type u} {β : Type v} (e : α ≃ β)
    (p : α → Bool) (q : β → Bool) (h : ∀ a, q (e a) = p a) :
    Satisfying α p ≃ Satisfying β q where
  toFun a := ⟨e a.val, (h a.val).trans a.property⟩
  invFun b := ⟨e.symm b.val, by
    rw [← h, e.apply_symm_apply]
    exact b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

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
    split <;> rfl
  right_inv p := by
    cases p with
    | inl a =>
      dsimp only
      simp only [dif_pos a.property]
    | inr b =>
      have h : ¬ q b.val = true := fun ha => disjoint b.val ⟨ha, b.property⟩
      dsimp only
      simp only [dif_neg h]

private theorem encodeAssignment_injective :
    Function.Injective (encodeAssignment (n := n)) := by
  intro a b h
  apply (assignmentWordEquiv n).injective
  exact Subtype.ext h

private theorem encodeAssignment_surjective_word (w : Mask) (hw : w.length = n) :
    ∃ a : Fin n → Bool, encodeAssignment a = w := by
  let z : SizedWord n := ⟨w, hw⟩
  exact ⟨(assignmentWordEquiv n).symm z,
    congrArg Subtype.val ((assignmentWordEquiv n).apply_symm_apply z)⟩

/-- Any complete, duplicate-free word enumeration computes the indexed
model count. Neither the enumeration order nor its representation is
part of the semantic model space. -/
theorem indexedCount_eq_list (xs : List Mask) (p : Assignment n → Bool)
    (q : Mask → Bool) (hm : ∀ w, w ∈ xs ↔ w.length = n)
    (hn : xs.Nodup) (heval : ∀ a, q (encodeAssignment a) = p a) :
    (Finset.univ.filter (fun a : Assignment n => p a = true)).card =
      (xs.filter q).length := by
  classical
  let ys := xs.filter q
  have hy : ys.Nodup := List.Nodup.sublist List.filter_sublist hn
  have he : (Finset.univ.filter (fun a : Assignment n => p a = true)).card =
      ys.toFinset.card := by
    apply Finset.card_bij (fun a _ => encodeAssignment a)
    · intro a ha
      have hs := (Finset.mem_filter.mp ha).2
      change encodeAssignment a ∈ ys.toFinset
      rw [List.mem_toFinset]
      change encodeAssignment a ∈ xs.filter q
      rw [List.mem_filter, hm]
      exact ⟨by simp [encodeAssignment], (heval a).trans hs⟩
    · intro a ha b hb hab
      exact encodeAssignment_injective hab
    · intro w hw
      change w ∈ ys.toFinset at hw
      rw [List.mem_toFinset] at hw
      change w ∈ xs.filter q at hw
      rw [List.mem_filter, hm] at hw
      obtain ⟨a, ha⟩ := encodeAssignment_surjective_word w hw.1
      have hs : p a = true := by
        rw [← heval a, ha]
        exact hw.2
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ha⟩
  exact he.trans (List.toFinset_card_of_nodup hy)

#print axioms assignmentWordEquiv
#print axioms modelWordEquiv
#print axioms predicateEquiv
#print axioms partitionEquiv
#print axioms indexedCount_eq_list
end GIR.ModelSpace
