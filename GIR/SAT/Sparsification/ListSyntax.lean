import GIR.CNF.Syntax

/-! Concrete list syntax for normalized width-three sparsification. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open GIR.CNF

abbrev Clause := List Literal

/-- Keep the last occurrence with respect to the supplied comparison,
using an explicitly charged scan of the suffix of the original list. -/
def dedupLast {α : Type} (eq : α → α → Bool) (xs : List α) : List α :=
  (xs.zipIdx.filter fun p => !(xs.drop (p.2+1)).any (eq p.1)).map Prod.fst

theorem dedupLast_cons {α : Type} (eq : α → α → Bool) (x : α) (xs : List α) :
    dedupLast eq (x::xs) = if xs.any (eq x) then dedupLast eq xs else x :: dedupLast eq xs := by
  unfold dedupLast
  rw [List.zipIdx_cons]
  simp only [List.filter_cons,List.drop_succ_cons,List.drop_zero,Nat.zero_add]
  have he : (xs.zipIdx 1).filter (fun p => !(xs.drop p.2).any (eq p.1)) =
      ((xs.zipIdx 0).filter fun p => !(xs.drop (p.2+1)).any (eq p.1)).map (fun p => (p.1,p.2+1)) := by
    rw [List.zipIdx_succ,List.filter_map]
    simp [Function.comp_def]
  rw [he]
  cases h : xs.any (eq x) <;> simp [h]

def subset (a b : Clause) : Bool := a.all fun x => b.contains x
def equivalent (a b : Clause) : Bool := subset a b && subset b a
def strictSubset (a b : Clause) : Bool := subset a b && !(subset b a)
def opposite (l : Literal) : Literal := (l.1,!l.2)
def tautology (c : Clause) : Bool := c.any fun l => c.contains (opposite l)
def absorb (f : Formula) : Formula :=
  (dedupLast equivalent f).filter fun c => !(f.any fun d => strictSubset d c)
def normalize (f : Formula) : Formula :=
  absorb ((f.map (dedupLast (· == ·))).filter fun c => !tautology c)

def selected (f : Formula) (w : Nat) (h : Clause) : Formula :=
  f.filter fun c => c.length == w && subset h c

def split (f : Formula) (w : Nat) (h : Clause) : Formula × Formula :=
  let keep := f.filter fun c => !(c.length == w && subset h c)
  let petals := (selected f w h).map fun c => c.filter fun x => !(h.contains x)
  (absorb (h::keep), absorb (keep ++ petals ++ h.map (fun l => [opposite l])))


end GIR.Complexity.PolyTSparsificationSyntax
