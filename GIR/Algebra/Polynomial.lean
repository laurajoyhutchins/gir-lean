import Lean

/-! Sparse signed polynomial operations and first-low-coordinate ownership, independent of retrieval. -/
namespace GIR.Counting

abbrev Exponent := List Nat
abbrev Poly := List (Exponent × Int)

def insertTerm (e : Exponent) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(e,c)]
  | (f,v)::rest =>
    if e == f then if c+v == 0 then rest else (e,c+v)::rest
    else (f,v)::insertTerm e c rest

def add (p q : Poly) : Poly := q.foldl (fun acc (e,c) => insertTerm e c acc) p
def neg (p : Poly) : Poly := p.map fun (e,c) => (e,-c)
def scalar (u : Nat) (z : Int) : Poly := insertTerm (List.replicate u 0) z []
def mul (p q : Poly) : Poly := p.foldl (fun acc (e,c) =>
  q.foldl (fun acc (f,v) => insertTerm (List.zipWith (·+·) e f) (c*v) acc) acc) []
def product (u : Nat) (ps : List Poly) : Poly := ps.foldl mul (scalar u 1)

/-- First low-degree coordinate owns the monomial. This counts its complete
    signed coefficient once, not one copy per qualifying axis. -/
def owner (cap : Nat) (e : Exponent) : Option Nat :=
  (e.zipIdx.find? (fun (d,_) => d ≤ cap)).map Prod.snd

end GIR.Counting
