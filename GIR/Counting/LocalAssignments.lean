import GIR.Counting.ClusterExpansion
import GIR.Counting.GenericLocality

open GIR.Algebra

/-! Concrete compatibility lemmas. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Geography

def clusterVars (p : Prepared) (axis color : Nat) : List Nat :=
  (List.range p.placement.variables.length).filter fun j =>
    p.placement.variables[j]![axis]! == color

theorem clusterVars_mem (p : Prepared) (axis color j : Nat) :
    j ∈ clusterVars p axis color ↔
      j < p.placement.variables.length ∧ p.placement.variables[j]![axis]! = color :=
  schemeClusterVars_mem (preparedView p) axis color j

theorem clusterVars_nodup (p : Prepared) (axis color : Nat) :
    (clusterVars p axis color).Nodup :=
  schemeClusterVars_nodup (preparedView p) axis color

def splitAssignment (p : Prepared) (axis : Nat) (x : Nat → Bool) (color : Nat) : Mask :=
  (clusterVars p axis color).map x

def joinAssignment (p : Prepared) (axis : Nat) (bs : Nat → Mask) (j : Nat) : Bool :=
  let c := p.placement.variables[j]![axis]!
  readBits (clusterVars p axis c) (bs c) j

theorem splitAssignment_mem (p : Prepared) (axis color : Nat) (x : Nat → Bool) :
    splitAssignment p axis x color ∈ words (clusterVars p axis color).length :=
  schemeSplitAssignment_mem (preparedView p) axis color x

theorem join_split (p : Prepared) (axis j : Nat) (x : Nat → Bool)
    (hj : j < p.placement.variables.length) :
    joinAssignment p axis (splitAssignment p axis x) j = x j :=
  schemeJoin_split (preparedView p) axis j x hj

theorem split_join (p : Prepared) (axis color : Nat) (bs : Nat → Mask)
    (hb : bs color ∈ words (clusterVars p axis color).length) :
    splitAssignment p axis (joinAssignment p axis bs) color = bs color :=
  schemeSplit_join (preparedView p) axis color bs hb

/-- Agreement is required only on the designated cluster. -/
def AgreeOn (p : Prepared) (axis color : Nat) (x y : Nat → Bool) : Prop :=
  ∀ j, p.placement.variables[j]![axis]! = color → x j = y j

theorem linearPart_congr (p : Prepared) (eta : Hints) (axis : Nat)
    (remote : Bool) (i : Incidence) (x y : Nat → Bool)
    (h : ∀ t ∈ i.terms, (t.degree[axis]! != 0) = remote → x t.varId = y t.varId) :
    linearPart p eta axis remote i x = linearPart p eta axis remote i y :=
  schemeLinearPart_congr (preparedView p) eta axis remote i x y h

/-- Exact equality, stronger than coefficient equivalence, on the
    reader's cluster whenever the marker coordinates are faithful. -/
theorem linearPart_local (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x y : Nat → Bool)
    (hm : ∀ t ∈ i.terms, t.degree[axis]! = 0 ↔
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]!)
    (h : AgreeOn p axis p.placement.predicates[i.edge.1]![axis]! x y) :
    linearPart p eta axis false i x = linearPart p eta axis false i y :=
  schemeLinearPart_local (preparedView p) eta axis i x y hm h

theorem linearPart_remote (p : Prepared) (eta : Hints) (axis : Nat)
    (i : Incidence) (x y : Nat → Bool)
    (hm : ∀ t ∈ i.terms, t.degree[axis]! = 0 ↔
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]!)
    (hs : ∀ t ∈ i.terms,
      p.placement.variables[t.varId]![axis]! = p.placement.predicates[i.edge.1]![axis]! ∨
      p.placement.variables[t.varId]![axis]! = p.placement.variables[i.edge.2]![axis]!)
    (h : AgreeOn p axis p.placement.variables[i.edge.2]![axis]! x y) :
    linearPart p eta axis true i x = linearPart p eta axis true i y :=
  schemeLinearPart_remote (preparedView p) eta axis i x y hm hs h

theorem clausePart_congr (p : Prepared) (eta : Hints) (axis row : Nat)
    (selected : List (Incidence × Bool)) (x y : Nat → Bool)
    (h : ∀ z ∈ selected, z.1.edge.1 = row →
      linearPart p eta axis false z.1 x = linearPart p eta axis false z.1 y) :
    clausePart p eta axis row selected x = clausePart p eta axis row selected y :=
  schemeClausePart_congr (preparedView p) eta axis row selected x y h

#print axioms clusterVars_mem
#print axioms splitAssignment_mem
#print axioms join_split
#print axioms split_join
#print axioms linearPart_congr
#print axioms linearPart_local
#print axioms linearPart_remote
#print axioms clausePart_congr

end GIR.Counting
