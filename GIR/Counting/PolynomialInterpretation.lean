import GIR.Algebra.Interpretation
import GIR.Counting.SchemeCounter

/-! A single parameterized decoder, clause, cluster and contraction.
The sparse specialization is definitionally the existing construction.
The relation theorem transfers every stage without duplicating a proof for
each backend. This module makes no change to the canonical counter. -/
namespace GIR.Counting
open GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def linearWith (a : MarkedAlgebra A) (s : Scheme I H) (eta : H)
    (axis : Nat) (remote : Bool) (i : I) (x : Nat → Bool) : A :=
  let c := if remote then 0 else s.adviceConstant eta i
  (s.terms i).foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      a.insert t.degree t.coefficient acc else acc) (a.constant s.width c)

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

section
variable {a : MarkedAlgebra A} {b : MarkedAlgebra B}
variable {R : A → B → Prop}

theorem linearWith_related (h : Interpretation a b R) (s : Scheme I H) (eta : H)
    (axis : Nat) (remote : Bool) (i : I) (x : Nat → Bool) :
    R (linearWith a s eta axis remote i x) (linearWith b s eta axis remote i x) := by
  unfold linearWith
  dsimp only
  apply GIR.foldl_related R _ _ _ _ _ (h.constant _ _)
  intro p q t _ hp
  by_cases ht : ((t.degree[axis]! != 0) == remote && x t.varId) = true
  · simpa only [ht, ite_true] using h.insert t.degree t.coefficient p q hp
  · simpa only [ht, Bool.false_eq_true, ite_false] using hp

theorem clauseFactorWith_related (h : Interpretation a b R) (s : Scheme I H)
    (eta : H) (axis : Nat) (x : Nat → Bool) (z : I × Bool) :
    R (clauseFactorWith a s eta axis x z) (clauseFactorWith b s eta axis x z) := by
  rcases z with ⟨i,selected⟩
  unfold clauseFactorWith
  dsimp only
  by_cases hs : selected = true
  · simpa only [hs, ite_true] using h.constant s.width (if s.positive i then -1 else 1)
  · simp only [hs, Bool.false_eq_true, ite_false]
    have hl := linearWith_related h s eta axis false i x
    by_cases hp : s.positive i = true
    · simpa only [hp, ite_true] using h.add _ _ _ _ (h.constant s.width 1) (h.neg _ _ hl)
    · simpa only [hp, Bool.false_eq_true, ite_false] using hl

theorem clauseWith_related (h : Interpretation a b R) (s : Scheme I H) (eta : H)
    (axis row : Nat) (selected : List (I × Bool)) (x : Nat → Bool) :
    R (clauseWith a s eta axis row selected x)
      (clauseWith b s eta axis row selected x) := by
  unfold clauseWith
  dsimp only
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  have hv := h.neg _ _ (product_map_related h s.width ins
    (clauseFactorWith a s eta axis x) (clauseFactorWith b s eta axis x)
    (clauseFactorWith_related h s eta axis x))
  change R (if ins.any Prod.snd then _ else _) (if ins.any Prod.snd then _ else _)
  by_cases ht : ins.any Prod.snd = true
  · simpa only [ht, ite_true] using hv
  · simpa only [ht, Bool.false_eq_true, ite_false] using h.add _ _ _ _ (h.constant s.width 1) hv

theorem clusterStepWith_related (h : Interpretation a b R) (s : Scheme I H)
    (eta gamma : H) (axis color : Nat) (selected : List (I × Bool))
    (vars rows : List Nat) (remotes : List (I × Bool))
    (p : A) (q : B) (bits : Mask) (hp : R p q) :
    R (clusterStepWith a s eta gamma axis color selected vars rows remotes p bits)
      (clusterStepWith b s eta gamma axis color selected vars rows remotes q bits) := by
  unfold clusterStepWith
  dsimp only
  let x := fun j => (vars.zip bits).any (fun (v,b) => v == j && b)
  have hv := product_append_map_related h s.width rows remotes
    (fun i => clauseWith a s eta axis i selected x)
    (fun i => clauseWith b s eta axis i selected x)
    (fun (i,_) => linearWith a s eta axis true i x)
    (fun (i,_) => linearWith b s eta axis true i x)
    (fun i => clauseWith_related h s eta axis i selected x)
    (fun z => by rcases z with ⟨i,k⟩; exact linearWith_related h s eta axis true i x)
  change R (if s.localChecks eta gamma axis color x then _ else _)
    (if s.localChecks eta gamma axis color x then _ else _)
  by_cases ht : s.localChecks eta gamma axis color x = true
  · simpa only [ht, ite_true] using h.add _ _ _ _ hp hv
  · simpa only [ht, Bool.false_eq_true, ite_false] using hp

theorem clusterWith_related (h : Interpretation a b R) (s : Scheme I H)
    (eta gamma : H) (axis color : Nat) (selected : List (I × Bool)) :
    R (clusterWith a s eta gamma axis color selected)
      (clusterWith b s eta gamma axis color selected) := by
  unfold clusterWith
  dsimp only
  apply GIR.foldl_related R _ _ _ _ _ h.zero
  intro p q bits _ hp
  exact clusterStepWith_related h s eta gamma axis color selected _ _ _ p q bits hp

/-- The reusable compositional interpretation theorem. No assumptions on
admission or ownership are necessary for this unobserved construction. -/
theorem contractionWith_related (h : Interpretation a b R) (s : Scheme I H)
    (eta gamma : H) (axis : Nat) (selection : Mask) :
    R (contractionWith a s eta gamma axis selection)
      (contractionWith b s eta gamma axis selection) :=
  product_map_related h s.width _ _ _
    (fun color => clusterWith_related h s eta gamma axis color (s.incidences.zip selection))
end

theorem linearWith_sparse (s : Scheme I H) (eta : H) (axis : Nat)
    (remote : Bool) (i : I) (x : Nat → Bool) :
    linearWith sparseAlgebra s eta axis remote i x = schemeLinearPart s eta axis remote i x := rfl

theorem clauseWith_sparse (s : Scheme I H) (eta : H) (axis row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    clauseWith sparseAlgebra s eta axis row selected x =
      schemeClausePart s eta axis row selected x := rfl

theorem clusterWith_sparse (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (selected : List (I × Bool)) :
    clusterWith sparseAlgebra s eta gamma axis color selected =
      schemeClusterSum s eta gamma axis color selected := rfl

theorem contractionWith_sparse (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) :
    contractionWith sparseAlgebra s eta gamma axis selection =
      product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection)) := rfl

/-- The scalar specialization is now a single application of the common
theorem; the zero-cap ownership proof is a separate boundary obligation. -/
theorem contractionWith_scalar (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) :
    atOne (product s.width ((List.range s.colors).map fun color =>
      schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) =
      contractionWith scalarAlgebra s eta gamma axis selection := by
  rw [← contractionWith_sparse]
  exact contractionWith_related sparse_scalar_interpretation s eta gamma axis selection

#print axioms contractionWith_related
#print axioms contractionWith_sparse
#print axioms contractionWith_scalar
end GIR.Counting
