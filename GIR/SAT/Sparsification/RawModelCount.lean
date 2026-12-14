import GIR.SAT.Sparsification.Bridge
import GIR.Foundations.BitWords

/-! The typed SAT count and GIR's finite binary-word model count describe
the same assignments, including unused variables. This is a proof-only
representation bridge, not a new counting implementation. -/
namespace GIR.SAT.Sparsification

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.RobustRetrieval

variable {n : Nat}

def listModelCount (n : Nat) (f : GIR.CNF.Formula) : Nat :=
  ((words n).filter fun w => evalList (fun j => w[j]!) f).length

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

private theorem encode_read (a : Fin n → Bool) (j : Nat) (hj : j < n) :
    (encodeAssignment a)[j]! = extend a j := by
  have hb : j < (encodeAssignment a).length := by simpa [encodeAssignment] using hj
  rw [getElem!_pos (encodeAssignment a) j hb]
  simp [encodeAssignment, extend, hj]

theorem encode_eval (F : RawCNF n) (a : Fin n → Bool) :
    evalList (fun j => (encodeAssignment a)[j]!) (toGIR F) =
      evalList (extend a) (toGIR F) := by
  have hp (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) :
      (encodeAssignment a)[l.variable.val]! = extend a l.variable.val :=
    encode_read a _ l.variable.isLt
  simp only [evalList, toGIR, List.all_map, List.any_map, Function.comp_def, hp]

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

/-- The upstream and GIR reference counts instantiate the common
indexed assignment correspondence. -/
theorem rawCount_eq_listModelCount (F : RawCNF n) :
    rawCount F = listModelCount n (toGIR F) := by
  classical
  rw [← count_toGIR F]
  exact indexedCount_eq_list (words n) _ _ (mem_words n) (words_nodup n)
    (encode_eval F)

#print axioms assignmentWordEquiv
#print axioms modelWordEquiv
#print axioms indexedCount_eq_list
#print axioms rawCount_eq_listModelCount
end GIR.SAT.Sparsification
