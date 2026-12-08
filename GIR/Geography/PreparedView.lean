import GIR.Geography.MarkedRetrieval

open GIR.Scheme

/-! Concrete adapter, independent of the counting algorithm. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

def unpack (width : Nat) : Nat → List Int → Hints
  | 0,_ => []
  | n+1,xs => xs.take width :: unpack width n (xs.drop width)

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

end GIR.Counting
