import GIR.SAT.Sparsification.CanonicalSerialization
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

private def encodeAssignment (a : Fin n → Bool) : Mask := List.ofFn a

private theorem encode_read (a : Fin n → Bool) (j : Nat) (hj : j < n) :
    (encodeAssignment a)[j]! = extend a j := by
  have hb : j < (encodeAssignment a).length := by simpa [encodeAssignment] using hj
  rw [getElem!_pos (encodeAssignment a) j hb]
  simp [encodeAssignment, extend, hj]

private theorem encode_eval (F : RawCNF n) (a : Fin n → Bool) :
    evalList (fun j => (encodeAssignment a)[j]!) (toGIR F) =
      evalList (extend a) (toGIR F) := by
  have hp (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) :
      (encodeAssignment a)[l.variable.val]! = extend a l.variable.val :=
    encode_read a _ l.variable.isLt
  simp only [evalList, toGIR, List.all_map, List.any_map, Function.comp_def, hp]

private theorem encodeAssignment_injective :
    Function.Injective (encodeAssignment (n := n)) := by
  intro a b h
  funext j
  have ha := encode_read a j.val j.isLt
  have hb := encode_read b j.val j.isLt
  rw [h] at ha
  have he := ha.symm.trans hb
  simpa [extend, j.isLt] using he

private theorem encodeAssignment_surjective_word (w : Mask) (hw : w.length = n) :
    ∃ a : Fin n → Bool, encodeAssignment a = w := by
  let a : Fin n → Bool := fun j => w[j.val]!
  refine ⟨a, ?_⟩
  apply List.ext_getElem (by simp [encodeAssignment, hw])
  intro j hj hwj
  simp only [encodeAssignment, List.getElem_ofFn, a]
  exact getElem!_pos w j hwj

/-- Count the same satisfying assignments via a bijection, not by assuming
the two reference enumerations agree. -/
theorem rawCount_eq_listModelCount (F : RawCNF n) :
    rawCount F = listModelCount n (toGIR F) := by
  classical
  let xs := (words n).filter fun w => evalList (fun j => w[j]!) (toGIR F)
  have hn : xs.Nodup := List.Nodup.sublist List.filter_sublist (words_nodup n)
  have he : (Finset.univ.filter (fun a : Fin n → Bool =>
      evalList (extend a) (toGIR F) = true)).card = xs.toFinset.card := by
    apply Finset.card_bij (fun a _ => encodeAssignment a)
    · intro a ha
      have hs := (Finset.mem_filter.mp ha).2
      change encodeAssignment a ∈ xs.toFinset
      rw [List.mem_toFinset]
      change encodeAssignment a ∈ (words n).filter _
      rw [List.mem_filter, mem_words]
      exact ⟨by simp [encodeAssignment], (encode_eval F a).trans hs⟩
    · intro a ha b hb hab
      exact encodeAssignment_injective hab
    · intro w hw
      change w ∈ xs.toFinset at hw
      rw [List.mem_toFinset] at hw
      change w ∈ (words n).filter _ at hw
      rw [List.mem_filter, mem_words] at hw
      obtain ⟨a, ha⟩ := encodeAssignment_surjective_word w hw.1
      have hs : evalList (extend a) (toGIR F) = true := by
        rw [← encode_eval F a, ha]
        exact hw.2
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ha⟩
  calc
    rawCount F = (Finset.univ.filter (fun a : Fin n → Bool =>
        evalList (extend a) (toGIR F) = true)).card := (count_toGIR F).symm
    _ = xs.toFinset.card := he
    _ = xs.length := List.toFinset_card_of_nodup hn
    _ = listModelCount n (toGIR F) := rfl

#print axioms rawCount_eq_listModelCount
end GIR.SAT.Sparsification
