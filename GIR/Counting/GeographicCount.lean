import GIR.Geography.MarkedRetrieval
import GIR.Counting.Algorithm

/-! Section 4 geographic counting on the prepared representation. All arithmetic is exact. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def unpack (width : Nat) : Nat → List Int → Hints
  | 0,_ => []
  | n+1,xs => xs.take width :: unpack width n (xs.drop width)

/-- A clause's polynomial is 1 minus its unsatisfied-literal product.
    Selecting remote incidences differentiates that product once at each
    selected slot. Empty selection includes the constant term 1. -/
def clausePart (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) : Poly :=
  let u := 2*p.placement.k
  let ins := selected.filter (fun e => e.1.edge.1 == row)
  let factors := ins.map fun (i,b) =>
    if b then scalar u (if i.positive then -1 else 1) else
      let l := linearPart p eta axis false i x
      if i.positive then add (scalar u 1) (neg l) else l
  let v := neg (product u factors)
  if ins.any Prod.snd then v else add (scalar u 1) v
/-- Each local factor uses only variables in its own cluster. In particular
    remote linear terms use the original requested variable's cluster. -/
def clusterSum (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) : Poly :=
  let u := 2*p.placement.k
  let vars := (List.range p.placement.variables.length).filter fun j =>
    p.placement.variables[j]![axis]! == color
  let rows := (List.range p.placement.predicates.length).filter fun i =>
    p.placement.predicates[i]![axis]! == color
  let remotes := selected.filter fun (i,b) => b &&
    p.placement.variables[i.edge.2]![axis]! == color
  (words vars.length).foldl (fun acc bits =>
    let assignment := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
    if localChecks p eta gamma axis color assignment then
      let locals := rows.map fun i => clausePart p eta axis i selected assignment
      let rs := remotes.map fun (i,_) => linearPart p eta axis true i assignment
      add acc (product u (locals ++ rs))
    else acc) []
def contract (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : Mask) : Int :=
  let selected := p.incidences.zip selection
  let prod := product (2*p.placement.k) ((List.range p.placement.g).map fun color =>
    clusterSum p eta gamma axis color selected)
  ((prod.filter fun (e,_) => owner cap e == some axis).map Prod.snd).sum

/-- The concrete occupied-copy construction viewed through the abstract
executable interface. The actual decoder and split checks are unchanged. -/
def preparedView (p : Prepared) : Scheme Incidence Hints where
  width := 2*p.placement.k
  colors := p.placement.g
  variables := p.placement.variables
  predicates := p.placement.predicates
  incidences := p.incidences
  edge := Incidence.edge
  positive := Incidence.positive
  terms := Incidence.terms
  adviceConstant := fun eta i => GIR.Linear.constant i.mask p.d
    (fun s => lookup p.keys eta[i.copy]! s)
  domains := hintDomains p
  unpack := unpack p.keys.length p.blocks.length
  localChecks := localChecks p
  advice := fun x => p.blocks.map fun b => hintVector p.keys b x (fun _ => true)

theorem schemeLinearPart_prepared (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x : Nat → Bool) :
    schemeLinearPart (preparedView p) eta axis remote i x = linearPart p eta axis remote i x := rfl

theorem schemeClausePart_prepared (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x : Nat → Bool) :
    schemeClausePart (preparedView p) eta axis row selected x =
      clausePart p eta axis row selected x := rfl

theorem schemeClusterSum_prepared (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (selected : List (Incidence × Bool)) :
    schemeClusterSum (preparedView p) eta gamma axis color selected =
      clusterSum p eta gamma axis color selected := rfl

theorem schemeContract_prepared (p : Prepared) (eta gamma : Hints) (axis cap : Nat)
    (selection : Mask) :
    schemeContract (preparedView p) eta gamma axis cap selection =
      contract p eta gamma axis cap selection := rfl

/-- The actual scheduled entry points now execute the scheme-parametric engine. -/
def countPrepared (p : Prepared) (cap : Nat) : Int :=
  countScheme (preparedView p) cap

/-- Exact definitional correspondence to the pre-extraction counting loop. -/
theorem countPrepared_original (p : Prepared) (cap : Nat) :
    countPrepared p cap =
      let domains := hintDomains p
      let unpackHints := unpack p.keys.length p.blocks.length
      foldChoices (fun etaFlat sum =>
        let eta := unpackHints etaFlat
        (List.range (2*p.placement.k)).foldl (fun sum axis =>
          foldChoices (fun gammaFlat sum =>
            let gamma := unpackHints gammaFlat
            foldMasks (fun mask sum => sum + contract p eta gamma axis cap mask)
              p.incidences.length cap [] sum) domains [] sum) sum) domains [] 0 := rfl

#print axioms schemeLinearPart_prepared
#print axioms schemeClausePart_prepared
#print axioms schemeClusterSum_prepared
#print axioms schemeContract_prepared
#print axioms countPrepared_original

/-- Finite-parameter executable gate. `cap` must cover the marker-degree
    average; this is checked using the actual coefficients, not guessed. -/
def countRun (g k d cap n : Nat) (f : Formula) : Option Nat := do
  let rows := f.map (List.map Prod.fst)
  if !validGraph n rows || d ≥ k then none else
  let p := place g k n rows
  if !placementOK n rows p || !balanceOK n rows p then none else
  let prep := prepare p d f
  if !supportOK prep cap then none else
  let z := countPrepared prep cap
  if z < 0 then none else some z.toNat

/-- The asymptotic route uses the theorem's rational delta and g, checks
    actual advice padding, and rejects a failed admission without a fallback.
    The explicit witness may be enormous; this is not a practical scheduler. -/
def admittedRun (a b g n : Nat) (f : Formula) : Option Nat := do
  if !(0 < a && 2*a < b && 2 ≤ g) then none else
  let k := universalK (4*b)
  let d := universalD a (4*b)
  let cap := 3*a*n/b
  let rows := f.map (List.map Prod.fst)
  if !validGraph n rows then none else
  let p := place g k n rows
  if !placementOK n rows p || !balanceOK n rows p || !globalBudgetOK n d a b p then
    none
  else
    let prep := prepare p d f
    if !supportOK prep cap then none else
    let z := countPrepared prep cap
    if z < 0 then none else some z.toNat

/-- Independent tiny-input oracle for tests only; never used by countRun. -/
def oracle (n : Nat) (f : Formula) : Nat :=
  ((words n).filter fun x => f.all fun row => row.any fun (j,b) => x[j]! == b).length

#eval countRun 2 1 0 1 2 [[(0,true),(1,true)]]
#eval countRun 2 1 0 2 2 [[(0,true)],[(1,false)]]
#eval countRun 2 1 0 0 2 []
#eval countRun 2 1 0 0 1 [[]]
#eval countRun 2 1 0 2 2 [[(0,true),(1,true)],[(0,false),(1,false)]]

end GIR.Counting
