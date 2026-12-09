import GIR.Scheme.Definition

open GIR.Scheme

open GIR.Algebra

/-! Counting engine on the abstract executable two-local scheme. This module
does not import a geographic construction or robust retrieval. -/
namespace GIR.Counting
open GIR.RobustRetrieval

/-- Enumerate a Cartesian product incrementally, without materializing it. -/
def foldChoices (f : List α → β → β) : List (List α) → List α → β → β
  | [],acc,z => f acc.reverse z
  | dom::rest,acc,z => dom.foldl (fun a v => foldChoices f rest (v::acc) a) z

/-- Enumerate only masks of weight at most cap; no rejected high-weight leaves. -/
def foldMasks (f : Mask → β → β) : Nat → Nat → Mask → β → β
  | 0,_,acc,z => f acc.reverse z
  | n+1,cap,acc,z =>
    let z' := foldMasks f n cap (false::acc) z
    if cap == 0 then z' else foldMasks f n (cap-1) (true::acc) z'
/-- A clause's polynomial is 1 minus its unsatisfied-literal product.
    Selecting remote incidences differentiates that product once at each
    selected slot. Empty selection includes the constant term 1. -/
def schemeClausePart (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  let u := s.width
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let factors := ins.map fun (i,b) =>
    if b then scalar u (if s.positive i then -1 else 1) else
      let l := schemeLinearPart s eta axis false i x
      if s.positive i then add (scalar u 1) (neg l) else l
  let v := neg (product u factors)
  if ins.any Prod.snd then v else add (scalar u 1) v
/-- Each local factor uses only variables in its own cluster. In particular
    remote linear terms use the original requested variable's cluster. -/
def schemeClusterSum (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) : Poly :=
  let u := s.width
  let vars := (List.range s.variables.length).filter fun j =>
    s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i =>
    s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    s.variables[(s.edge i).2]![axis]! == color
  (words vars.length).foldl (fun acc bits =>
    let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if s.localChecks eta gamma axis color assignment then
      let locals := rows.map fun i => schemeClausePart s eta axis i selected assignment
      let rs := remotes.map fun (i,_) => schemeLinearPart s eta axis true i assignment
      add acc (product u (locals ++ rs))
    else acc) []
def schemeContract (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  let selected := s.incidences.zip selection
  let prod := product (s.width) ((List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color selected)
  ((prod.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

/-- One geographic traversal, shared by the reference and dense contraction. -/
abbrev countWithContraction (s : Scheme I H) (cap : Nat)
    (contract : H → H → Nat → Nat → Mask → Int) : Int :=
  let domains := s.domains
  let unpackHints := s.unpack
  foldChoices (fun etaFlat sum =>
    let eta := unpackHints etaFlat
    (List.range (s.width)).foldl (fun sum axis =>
      foldChoices (fun gammaFlat sum =>
        let gamma := unpackHints gammaFlat
        foldMasks (fun mask sum => sum + contract eta gamma axis cap mask)
          s.incidences.length cap [] sum) domains [] sum) sum) domains [] 0

/-- Reference geographic count. -/
def countWithScheme (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s cap (schemeContract s)

end GIR.Counting
