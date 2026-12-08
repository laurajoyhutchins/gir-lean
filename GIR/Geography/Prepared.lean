import GIR.CSP.Instance
import GIR.Scheme.Executable
import GIR.Geography.Embedding
import GIR.RobustRetrieval.Coefficient

/-! Executable prepared retrieval, advice domains, split checks and support. No counting algorithm is imported. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def mismatches (x y : Address) : Exponent := List.zipWith (fun a b => if a == b then 0 else 1) x y

structure Incidence where
  edge : Edge
  copy : Nat
  mask : Mask
  positive : Bool
  terms : List LinearTerm
  deriving Repr

structure Prepared where
  placement : Placement
  keys : List Mask
  blocks : List (List Slot)
  incidences : List Incidence
  d : Nat
  deriving Repr

def prepare (p : Placement) (d : Nat) (f : Formula) : Prepared :=
  let bs := copies p
  let ins := bs.zipIdx.flatMap fun (b,i) => b.map fun s =>
    let pred := p.predicates[s.edge.1]!
    let lit := (f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)
    let terms := b.filterMap fun t =>
      let c := GIR.Linear.coefficient s.mask t.mask d
      if c == 0 then none else some ⟨t.edge.2,c,mismatches pred p.variables[t.edge.2]!⟩
    ⟨s.edge,i,s.mask,(lit.map Prod.snd).getD false,terms⟩
  ⟨p,hintKeys (2*p.k) d,bs,ins,d⟩

/-- Execute the same preparation with the closed-form coefficient, preserving
all occupied-copy ordering, signs, and zero filtering. The reference remains
available to the finite-machine and structural receipt proofs. -/
def prepareFast (p : Placement) (d : Nat) (f : Formula) : Prepared :=
  let bs := copies p
  let ins := bs.zipIdx.flatMap fun (b,i) => b.map fun s =>
    let pred := p.predicates[s.edge.1]!
    let lit := (f[s.edge.1]!).find? (fun l => l.1 == s.edge.2)
    let terms := b.filterMap fun t =>
      let c := GIR.Linear.coefficientFast s.mask t.mask d
      if c == 0 then none else some ⟨t.edge.2,c,mismatches pred p.variables[t.edge.2]!⟩
    ⟨s.edge,i,s.mask,(lit.map Prod.snd).getD false,terms⟩
  ⟨p,hintKeys (2*p.k) d,bs,ins,d⟩

theorem prepareFast_eq (p : Placement) (d : Nat) (f : Formula) :
    prepareFast p d f = prepare p d f := by
  simp [prepareFast, prepare, GIR.Linear.coefficientFast_eq]

#print axioms prepareFast_eq

abbrev Hints := List (List Int)

def hintVector (keys : List Mask) (b : List Slot) (x : Nat → Bool) (side : Slot → Bool) :
    List Int := keys.map fun u =>
  ((b.filter fun s => side s && disjoint u s.mask && x s.edge.2).length : Int)

def hintDomains (p : Prepared) : List (List Int) :=
  p.blocks.flatMap fun b => p.keys.map fun _ => (List.range (b.length+1)).map Int.ofNat
def localChecks (p : Prepared) (eta gamma : Hints) (axis color : Nat)
    (x : Nat → Bool) : Bool :=
  p.blocks.zipIdx |>.all fun (b,i) =>
    match b.head? with
    | none => true
    | some s =>
      let l := s.labels.1[axis]!
      let r := s.labels.2[axis]!
      (color != l || hintVector p.keys b x (fun t => !t.mask[axis]!) == gamma[i]!) &&
      (color != r || List.zipWith (·+·) gamma[i]!
        (hintVector p.keys b x (fun t => t.mask[axis]!)) == eta[i]!)
/-- Verify the actual placement and that every nonzero linear coefficient
    has the 2-local support and distance bound needed for ownership. -/
def supportOK (p : Prepared) (cap : Nat) : Bool :=
  p.incidences.all (fun i => i.terms.all (fun t =>
    t.degree.length == 2*p.placement.k &&
    (List.range (2*p.placement.k)).all (fun a =>
      p.placement.variables[t.varId]![a]! == p.placement.predicates[i.edge.1]![a]! ||
      p.placement.variables[t.varId]![a]! == p.placement.variables[i.edge.2]![a]!))) &&
  (p.incidences.map (fun i => (i.terms.map (fun t => t.degree.sum)).foldl max 0)).sum ≤
    (2*p.placement.k)*cap

end GIR.Counting
