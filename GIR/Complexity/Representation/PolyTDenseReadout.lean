import GIR.Complexity.Representation.PolyTOwnedFold
import ToTuring.Lib.List2
import GIR.Counting.DenseContract

/-! Typed signed readout of the contiguous owned suffix of a dense table.
The list is the compiler encoding view, not a second polynomial algebra.
The existing dense contraction refinement supplies the table shape. -/
namespace GIR.Complexity.PolyTDenseReadout
open Groundwork PolyTSignedTotals PolyTOwnedFold

def foldCoefficients (xs : List Int) (a : SignedTotals) : SignedTotals :=
  xs.foldl (fun acc z => acc.addInt z) a

theorem foldCoefficients_value (xs : List Int) (a : SignedTotals) :
    (foldCoefficients xs a).value = a.value + xs.sum := by
  induction xs generalizing a with
  | nil => simp [foldCoefficients]
  | cons z zs ih =>
    change (foldCoefficients zs (a.addInt z)).value = a.value + (z :: zs).sum
    rw [ih, SignedTotals.addInt_value, List.sum_cons]
    omega

theorem foldCoefficients_poly :
    PolyT (fun p : List Int × SignedTotals => foldCoefficients p.1 p.2) := by
  unfold foldCoefficients
  refine PolyT.foldl_add
    (g := fun (_ : List Int × SignedTotals) (a : SignedTotals) (z : Int) => a.addInt z)
    (by fun_prop) (by fun_prop) ?_
    ⟨fun n => n+4, PB.id'.add (PB.const 4), ?_⟩
  · exact PolyT.comp
      (g := fun p : (List Int × SignedTotals) × SignedTotals × Int => (p.2.1,p.2.2))
      addInt_poly (by fun_prop)
  · intro p a z hz
    have hm := len_le_of_mem hz
    have hi := encoded_fst_le p.1 p.2
    have hs := addInt_len a z
    omega

/-- Read only the final cap+1 entries, in increasing index order.
No ownership flags, exponent keys or uncharged integer accumulation. -/
def ownedSuffix (cap : Nat) (xs : List Int) (a : SignedTotals) : SignedTotals :=
  foldCoefficients (xs.drop (xs.length - (cap+1))) a

theorem ownedSuffix_value (cap : Nat) (xs : List Int) (a : SignedTotals) :
    (ownedSuffix cap xs a).value = a.value + (xs.drop (xs.length - (cap+1))).sum :=
  foldCoefficients_value _ _

theorem ownedSuffix_poly :
    PolyT (fun p : Nat × List Int × SignedTotals => ownedSuffix p.1 p.2.1 p.2.2) := by
  unfold ownedSuffix
  exact PolyT.comp
    (g := fun p : Nat × List Int × SignedTotals =>
      (p.2.1.drop (p.2.1.length - (p.1+1)),p.2.2))
    foldCoefficients_poly (by fun_prop)

open GIR.Algebra.OwnershipQuotient

private theorem cellSum_shift (n : Nat) (f : Nat → Int) :
    cellSum (n+1) f = f 0 + cellSum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih =>
    simp only [cellSum] at ih ⊢
    omega

/-- Reindex the existing coefficient summation as the actual suffix read.
The equality of lengths is essential; no zero padding is implicit. -/
private theorem cellSum_drop (xs : List Int) (b n : Nat)
    (h : xs.length = b+n) :
    cellSum n (fun i => xs.getD (b+i) 0) = (xs.drop b).sum := by
  induction xs generalizing b n with
  | nil =>
    have hb : b = 0 := by simp at h; omega
    have hn : n = 0 := by simp at h; omega
    subst b
    subst n
    rfl
  | cons x xs ih =>
    cases b with
    | zero =>
      cases n with
      | zero => simp at h
      | succ n =>
        have ht : xs.length = 0+n := by simp at h ⊢; omega
        rw [cellSum_shift]
        simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
          List.drop_zero, List.sum_cons]
        simpa using congrArg (fun z : Int => x+z) (ih 0 n ht)
    | succ b =>
      have ht : xs.length = b+n := by simp at h; omega
      simpa [Nat.succ_add, List.getD_cons_succ] using ih b n ht

/-- The compiler list view reads precisely the existing owned coefficient
suffix of the bounded table, with no exponent scan or supplied flags. -/
theorem ownedSuffix_array_value (cap axis : Nat) (xs : Array Int)
    (a : SignedTotals) (h : xs.size = cells cap axis) :
    (ownedSuffix cap xs.toList a).value =
      a.value + ownedTable cap axis (arrayTable cap axis xs) := by
  rw [ownedSuffix_value]
  have hb : cells cap axis - (cap+1) + (cap+1) = cells cap axis :=
    Nat.sub_add_cancel (cells_base_le cap axis)
  have hl : xs.toList.length = cells cap axis - (cap+1) + (cap+1) := by
    simpa [hb] using h
  have hs := cellSum_drop xs.toList (cells cap axis - (cap+1)) (cap+1) hl
  rw [show xs.toList.length = cells cap axis by simpa using h, ← hs]
  congr 1
  unfold ownedTable
  apply cellSum_congr
  intro i hi
  have hk : cells cap axis - (cap+1) + i < cells cap axis := by omega
  simp [read, hk, arrayTable, arrayRead, List.getD_eq_getElem?_getD]

/-- Direct typed readout of the canonical streamed contraction, linked
to its existing sparse reference observation by the common refinement. -/
theorem ownedSuffix_contract_value (s : GIR.Scheme.Scheme I H)
    (eta gamma : H) (axis cap : Nat) (mask : GIR.Counting.Mask)
    (a : SignedTotals) :
    (ownedSuffix cap (GIR.Counting.schemeContractTable s eta gamma axis cap mask).toList a).value =
      a.value + GIR.Counting.schemeContract s eta gamma axis cap mask := by
  have h := GIR.Counting.schemeContractTable_refines s eta gamma axis cap mask
  rw [ownedSuffix_array_value cap axis _ a h.1]
  exact congrArg (fun z : Int => a.value + z)
    (GIR.Counting.schemeContractDense_eq s eta gamma axis cap mask)

example : (ownedSuffix 1 [9, -7, 2, -3] ⟨0,0⟩).value = -1 := by decide
example : (ownedSuffix 0 [4, -2, 0] ⟨2,1⟩).value = 1 := by decide
example : (ownedSuffix 3 [] ⟨2,5⟩).value = -3 := by decide

#print axioms foldCoefficients_value
#print axioms foldCoefficients_poly
#print axioms ownedSuffix_poly
#print axioms ownedSuffix_array_value
#print axioms ownedSuffix_contract_value
end GIR.Complexity.PolyTDenseReadout
