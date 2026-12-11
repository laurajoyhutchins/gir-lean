import GIR.Algebra.Polynomial
import GIRSignedFold
import ToTuring.Lib.List3

/-! Producer-side certificates for the original sparse polynomial operations.
The prefix/suffix split implements the existing first-match insertion,
including cancellation and repeated keys. No new physical insertion
machine and no assumption that the input keys are distinct. -/
namespace GIR.Complexity.PolyTPolynomial
open Groundwork GIR.Algebra

abbrev Term := Exponent × Int
abbrev InsertInput := Exponent × Int × Poly

def misses (e : Exponent) (t : Term) : Bool := !(decide (e = t.1))

def finishInsert (e : Exponent) (c : Int) (suffix : Poly) : Poly :=
  match suffix with
  | [] => if c = 0 then [] else [(e,c)]
  | t :: rest => if c+t.2 = 0 then rest else (e,c+t.2)::rest

theorem insert_split (e : Exponent) (c : Int) (p : Poly) :
    insertTerm e c p =
      p.takeWhile (misses e) ++ finishInsert e c (p.dropWhile (misses e)) := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insertTerm, finishInsert, h]
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      by_cases hz : c+v = 0 <;> simp [insertTerm, misses, finishInsert, hz]
    · simp [insertTerm, misses, h, ih]

theorem neg_poly : PolyT (GIR.Algebra.neg : Poly → Poly) := by
  unfold GIR.Algebra.neg
  fun_prop

theorem misses_poly : PolyT (fun p : Exponent × Term => misses p.1 p.2) := by
  unfold misses
  fun_prop

theorem insert_poly :
    PolyT (fun p : InsertInput => insertTerm p.1 p.2.1 p.2.2) := by
  have hm : PolyT (fun p : InsertInput × Term => misses p.1.1 p.2) :=
    PolyT.comp (g := fun p : InsertInput × Term => (p.1.1,p.2)) misses_poly (by fun_prop)
  have hl : PolyT (fun p : InsertInput => p.2.2) := by fun_prop
  have hpre : PolyT (fun p : InsertInput => p.2.2.takeWhile (misses p.1)) :=
    PolyT.takeWhile hm hl
  have hsuf : PolyT (fun p : InsertInput => p.2.2.dropWhile (misses p.1)) :=
    PolyT.dropWhile hm hl
  have hn : PolyT (fun p : InsertInput =>
      if p.2.1 = 0 then ([] : Poly) else [(p.1,p.2.1)]) := by
    fun_prop
  have hc : PolyT (fun p : InsertInput × Term × Poly =>
      if p.1.2.1+p.2.1.2 = 0 then p.2.2 else
        (p.1.1,p.1.2.1+p.2.1.2)::p.2.2) := by
    fun_prop
  have hf : PolyT (fun p : InsertInput =>
      finishInsert p.1 p.2.1 (p.2.2.dropWhile (misses p.1))) :=
    (PolyT.listCases (f := fun (p : InsertInput) (t : Term) (r : Poly) =>
      if p.2.1+t.2 = 0 then r else (p.1,p.2.1+t.2)::r) hsuf hn hc).congr
      (fun p => by cases p.2.2.dropWhile (misses p.1) <;> rfl)
  exact (PolyT.append hpre hf).congr (fun p => (insert_split _ _ _).symm)

/-- The size of an insertion is bounded by the old polynomial and
the encoded input term. This also covers coefficient cancellation. -/
theorem insert_len (e : Exponent) (c : Int) (p : Poly) :
    len (insertTerm e c p) ≤ len p + len (e,c) + 2 := by
  induction p with
  | nil =>
    by_cases h : c = 0
    · simp [insertTerm,h]
      omega
    · simp only [insertTerm,h,beq_iff_eq,ite_false,len_cons]
      omega
  | cons t ts ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f
    · subst f
      have hs := GIR.AnthropicProbe.signedAdd_len c v
      by_cases hz : c+v = 0
      · simp only [insertTerm,beq_self_eq_true,ite_true,hz, len_cons]
        omega
      · simp only [insertTerm,beq_self_eq_true,ite_true,beq_iff_eq,hz,ite_false,len_cons,len_pair]
        omega
    · simp only [insertTerm,beq_iff_eq,h,ite_false,len_cons]
      omega

/-- The actual polynomial addition, using the existing bounded fold
theorem and the insertion length bound rather than a custom controller. -/
theorem add_poly : PolyT (fun p : Poly × Poly => GIR.Algebra.add p.1 p.2) := by
  unfold GIR.Algebra.add
  refine PolyT.foldl_add (g := fun (_ : Poly × Poly) (a : Poly) (t : Term) =>
    insertTerm t.1 t.2 a) (by fun_prop) (by fun_prop) ?_
    ⟨fun n => n+2, PB.id'.add (PB.const 2), ?_⟩
  · exact PolyT.comp (g := fun p : (Poly × Poly) × Poly × Term =>
      (p.2.2.1,p.2.2.2,p.2.1)) insert_poly (by fun_prop)
  · intro p a t ht
    have hm := len_le_of_mem ht
    have hp : len p.2 ≤ len (p.1,p.2) := by
      rw [len_pair]
      omega
    have hp' : len p.2 ≤ len p := by
      rcases p with ⟨p,q⟩
      exact hp
    have hg := insert_len t.1 t.2 a
    have he : (t.1,t.2) = t := Prod.eta _
    rw [he] at hg
    change len (insertTerm t.1 t.2 a) ≤ len a + (len p + 2)
    exact hg.trans (by omega)

#print axioms insert_split
#print axioms neg_poly
#print axioms insert_poly
#print axioms insert_len
#print axioms add_poly
end GIR.Complexity.PolyTPolynomial
