import ToTuring.Lib.Int
import ToTuring.Lib.List3
import GIR.Algebra.Evaluation

/-! A small GIR-specific vertical slice: compile the original signed
all-ones readout through PolyT's existing bounded fold. This is not
owned-coefficient contraction or a complete counting algorithm. -/
namespace GIR.AnthropicProbe
open Groundwork
open GIR.Algebra

/-- Sign changes and cancellation do not invalidate binary size growth.
The estimate is the signed analogue of the upstream natural-sum bound. -/
theorem signedAdd_len (c e : Int) : len (c+e) ≤ len c + len e := by
  have h : Nat.size (c.natAbs+e.natAbs) ≤
      Nat.size c.natAbs + Nat.size e.natAbs + 1 := by
    rw [Nat.size_le]
    have h1 := Nat.lt_size_self c.natAbs
    have h2 := Nat.lt_size_self e.natAbs
    have h3 : 2^Nat.size c.natAbs ≤ 2^(Nat.size c.natAbs+Nat.size e.natAbs) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2^Nat.size e.natAbs ≤ 2^(Nat.size c.natAbs+Nat.size e.natAbs) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega
  have hs := (Nat.size_le_size (Int.natAbs_add_le c e)).trans h
  rw [len_int, len_int, len_int]
  omega

private theorem signedFold_eq (p : Poly) (c : Int) :
    p.foldl (fun a t => a+t.2) c = c+atOne p := by
  induction p generalizing c with
  | nil => simp [atOne]
  | cons t p ih =>
    rw [List.foldl_cons, ih]
    change c+t.2+atOne p = c+(t.2+atOne p)
    exact Int.add_assoc _ _ _

/-- The actual GIR scalar readout, without a new polynomial
representation or host-side evaluation oracle. The compiler's prefix
bound is in encoded input length, not coefficient magnitude. -/
theorem atOne_poly : PolyT (atOne : Poly → Int) := by
  have h : PolyT (fun p : Poly => p.foldl (fun c t => c+t.2) (0 : Int)) := by
    refine PolyT.foldl_add (g := fun (_ : Poly) (c : Int) (t : Exponent × Int) => c+t.2)
      (by fun_prop) (by fun_prop) (by fun_prop) ⟨id, PB.id', ?_⟩
    intro p c t ht
    have hentry := len_le_of_mem ht
    rw [len_pair] at hentry
    have hcoeff : len t.2 ≤ len p := by omega
    exact (signedAdd_len c t.2).trans (Nat.add_le_add_left hcoeff _)
  exact h.congr fun p => by rw [signedFold_eq, Int.zero_add]

#print axioms signedAdd_len
#print axioms atOne_poly

end GIR.AnthropicProbe
