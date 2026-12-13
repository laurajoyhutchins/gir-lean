import GIR.Scheme.Definition
import GIR.Foundations.FiniteEnumeration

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

theorem foldChoices_cartesian (f : List α → β → β) (ds : List (List α))
    (pre : List α) (z : β) :
    foldChoices f ds pre z = (GIR.cartesianWords ds).foldl (fun a d => f (pre.reverse++d) a) z := by
  induction ds generalizing pre z with
  | nil => simp [foldChoices]
  | cons dom ds ih =>
    rw [foldChoices,GIR.cartesianWords,List.foldl_flatMap]
    congr 1
    funext a v
    rw [ih,List.foldl_map]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Enumerate only masks of weight at most cap; no rejected high-weight leaves. -/
def foldMasks (f : Mask → β → β) : Nat → Nat → Mask → β → β
  | 0,_,acc,z => f acc.reverse z
  | n+1,cap,acc,z =>
    let z' := foldMasks f n cap (false::acc) z
    if cap == 0 then z' else foldMasks f n (cap-1) (true::acc) z'

def clauseFactorWith (a : MarkedAlgebra A) (s : Scheme I H) (eta : H)
    (axis : Nat) (x : Nat → Bool) (z : I × Bool) : A :=
  match z with
  | (i,b) =>
    if b then a.constant s.width (if s.positive i then -1 else 1) else
      let l := linearWith a s eta axis false i x
      if s.positive i then a.add (a.constant s.width 1) (a.neg l) else l

def clauseWith (a : MarkedAlgebra A) (s : Scheme I H) (eta : H)
    (axis row : Nat) (selected : List (I × Bool)) (x : Nat → Bool) : A :=
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let v := a.neg (a.product s.width (ins.map (clauseFactorWith a s eta axis x)))
  if ins.any Prod.snd then v else a.add (a.constant s.width 1) v

def clusterStepWith (a : MarkedAlgebra A) (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool))
    (vars rows : List Nat) (remotes : List (I × Bool)) (acc : A) (bits : Mask) : A :=
  let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
  if s.localChecks eta gamma axis color assignment then
    let locals := rows.map fun i => clauseWith a s eta axis i selected assignment
    let rs := remotes.map fun (i,_) => linearWith a s eta axis true i assignment
    a.add acc (a.product s.width (locals ++ rs))
  else acc

def clusterWith (a : MarkedAlgebra A) (s : Scheme I H) (eta gamma : H)
    (axis color : Nat) (selected : List (I × Bool)) : A :=
  let vars := (List.range s.variables.length).filter fun j =>
    s.variables[j]![axis]! == color
  let rows := (List.range s.predicates.length).filter fun i =>
    s.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    s.variables[(s.edge i).2]![axis]! == color
  (words vars.length).foldl (clusterStepWith a s eta gamma axis color selected vars rows remotes)
    a.zero

/-- The unobserved contraction; ownership is intentionally external. -/
def contractionWith (a : MarkedAlgebra A) (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) : A :=
  a.product s.width ((List.range s.colors).map fun color =>
    clusterWith a s eta gamma axis color (s.incidences.zip selection))

/-- A clause's polynomial is 1 minus its unsatisfied-literal product.
    Selecting remote incidences differentiates that product once at each
    selected slot. Empty selection includes the constant term 1. -/
def schemeClausePart (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Poly :=
  clauseWith sparseAlgebra s eta axis row selected x

/-- Concrete sparse clause equation for structural proofs. -/
theorem schemeClausePart_unfold (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool)  :
    schemeClausePart s eta axis row selected x =
  (let u := s.width
    let ins := selected.filter (fun e => (s.edge e.1).1 == row)
    let factors := ins.map fun (i,b) =>
      if b then scalar u (if s.positive i then -1 else 1) else
        let l := schemeLinearPart s eta axis false i x
        if s.positive i then add (scalar u 1) (neg l) else l
    let v := neg (product u factors)
    if ins.any Prod.snd then v else add (scalar u 1) v) := rfl

/-- Each local factor uses only variables in its own cluster. In particular
    remote linear terms use the original requested variable's cluster. -/
def schemeClusterSum (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) : Poly :=
  clusterWith sparseAlgebra s eta gamma axis color selected

/-- Concrete sparse cluster equation for structural proofs. -/
theorem schemeClusterSum_unfold (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool))  :
    schemeClusterSum s eta gamma axis color selected =
  (let u := s.width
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
      else acc) []) := rfl

def schemeContract (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  let prod := contractionWith sparseAlgebra s eta gamma axis selection
  ((prod.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

/-- Owned observation of the sparse specialization of the common contraction. -/
theorem schemeContract_unfold (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask)  :
    schemeContract s eta gamma axis cap selection =
  (let selected := s.incidences.zip selection
    let prod := product (s.width) ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color selected)
    ((prod.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum) := rfl

/-- The common streamed traversal. The axes, mask visitor and contraction
are explicit so a specialization changes only the relevant boundary.
No Cartesian product of advice or masks is allocated by this traversal. -/
def countWithTraversal (s : Scheme I H) (axes : List Nat)
    (visitMasks : (Mask → Int → Int) → Int → Int)
    (contract : H → H → Nat → Mask → Int) : Int :=
  let domains := s.domains
  let unpackHints := s.unpack
  foldChoices (fun etaFlat sum =>
    let eta := unpackHints etaFlat
    axes.foldl (fun sum axis =>
      foldChoices (fun gammaFlat sum =>
        let gamma := unpackHints gammaFlat
        visitMasks (fun mask sum => sum + contract eta gamma axis mask) sum)
        domains [] sum) sum) domains [] 0

/-- Standard bounded-mask traversal, shared by all contraction backends. -/
abbrev countWithContraction (s : Scheme I H) (axes : List Nat) (cap : Nat)
    (contract : H → H → Nat → Mask → Int) : Int :=
  countWithTraversal s axes
    (fun f z => foldMasks f s.incidences.length cap [] z) contract

/-- Pointwise replacement of a contraction leaves the entire count unchanged. -/
theorem countWithContraction_congr (s : Scheme I H) (axes : List Nat) (cap : Nat)
    (p q : H → H → Nat → Mask → Int)
    (h : ∀ eta gamma axis m, p eta gamma axis m = q eta gamma axis m) :
    countWithContraction s axes cap p = countWithContraction s axes cap q :=
  congrArg (countWithContraction s axes cap) (funext fun eta =>
    funext fun gamma => funext fun axis => funext fun m => h eta gamma axis m)

/-- Actual geographic algorithm, with explicit parameters. No global
    assignment enumeration, no default count on failed admission. -/
def countWithScheme (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s (List.range s.width) cap
    (fun eta gamma axis mask => schemeContract s eta gamma axis cap mask)

#print axioms countWithContraction_congr

/-- The unobserved sparse contraction polynomial of the shared algebra. -/
def contractPoly (s : Scheme I H) (eta gamma : H) (axis : Nat) (mask : Mask) : Poly :=
  contractionWith sparseAlgebra s eta gamma axis mask

end GIR.Counting
