import GIR.Counting.SchemeCounter
import GIR.Algebra.CoefficientScatter

/-! Direct dense factor generation with the original sparse engine only
as a reference specification. No sparse polynomial is generated at runtime. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.RobustRetrieval

def schemeLinearDense (s : Scheme I H) (eta : H) (axis cap : Nat) (remote : Bool)
    (i : I) (x : Nat → Bool) : Array Int :=
  (s.terms i).foldl (fun acc t =>
    if (t.degree[axis]! != 0) == remote && x t.varId then
      scatterTerm cap axis acc (t.degree,t.coefficient) else acc)
    (scalarArray cap axis s.width (if remote then 0 else s.adviceConstant eta i))

theorem schemeLinearDense_refines (s : Scheme I H) (eta : H) (axis cap : Nat) (remote : Bool)
    (i : I) (x : Nat → Bool) :
    Refines cap axis (schemeLinearDense s eta axis cap remote i x) (schemeLinearPart s eta axis remote i x) := by
  unfold schemeLinearDense schemeLinearPart
  apply fold_refines (Refines cap axis) _ _ _ _ _ (scalar_refines _ _ _ _)
  intro p q t _ h
  split
  · exact term_refines _ _ _ _ _ _ h
  · exact h

def schemeClauseDense (s : Scheme I H) (eta : H) (axis cap row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) : Array Int :=
  let u := s.width
  let ins := selected.filter (fun e => (s.edge e.1).1 == row)
  let factors := ins.map fun (i,b) =>
    if b then scalarArray cap axis u (if s.positive i then -1 else 1) else
      let l := schemeLinearDense s eta axis cap false i x
      if s.positive i then addArray cap axis (scalarArray cap axis u 1) (negArray cap axis l) else l
  let v := negArray cap axis (productArray cap axis u factors)
  if ins.any Prod.snd then v else addArray cap axis (scalarArray cap axis u 1) v

theorem schemeClauseDense_refines (s : Scheme I H) (eta : H) (axis cap row : Nat)
    (selected : List (I × Bool)) (x : Nat → Bool) :
    Refines cap axis (schemeClauseDense s eta axis cap row selected x) (schemeClausePart s eta axis row selected x) := by
  unfold schemeClauseDense schemeClausePart
  dsimp only
  have hp := product_refines cap axis s.width (selected.filter (fun e => (s.edge e.1).1 == row))
    (fun (i,b) => if b then scalarArray cap axis s.width (if s.positive i then -1 else 1) else
      let l := schemeLinearDense s eta axis cap false i x
      if s.positive i then addArray cap axis (scalarArray cap axis s.width 1) (negArray cap axis l) else l)
    (fun (i,b) => if b then scalar s.width (if s.positive i then -1 else 1) else
      let l := schemeLinearPart s eta axis false i x
      if s.positive i then add (scalar s.width 1) (neg l) else l) (by
        rintro ⟨i,b⟩ _
        dsimp only
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          split
          · exact add_refines _ _ _ _ _ _ (scalar_refines _ _ _ _) (neg_refines _ _ _ _ (schemeLinearDense_refines _ _ _ _ _ _ _))
          · exact schemeLinearDense_refines _ _ _ _ _ _ _
        · exact scalar_refines _ _ _ _)
  have hv := neg_refines _ _ _ _ hp
  split
  · exact hv
  · exact add_refines _ _ _ _ _ _ (scalar_refines _ _ _ _) hv

def schemeClusterDense (s : Scheme I H) (eta gamma : H) (axis cap color : Nat)
    (selected : List (I × Bool)) : Array Int :=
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
      let locals := rows.map fun i => schemeClauseDense s eta axis cap i selected assignment
      let rs := remotes.map fun (i,_) => schemeLinearDense s eta axis cap true i assignment
      addArray cap axis acc (productArray cap axis u (locals ++ rs))
    else acc) (zeroArray cap axis)

theorem schemeClusterDense_refines (s : Scheme I H) (eta gamma : H) (axis cap color : Nat)
    (selected : List (I × Bool)) :
    Refines cap axis (schemeClusterDense s eta gamma axis cap color selected) (schemeClusterSum s eta gamma axis color selected) := by
  unfold schemeClusterDense schemeClusterSum
  dsimp only
  apply fold_refines (Refines cap axis) _ _ _ _ _ (zero_refines _ _)
  intro p q bits _ h
  split
  · apply add_refines _ _ _ _ _ _ h
    unfold productArray product
    rw [List.foldl_append, List.foldl_append]
    apply productFold_refines
    · apply productFold_refines
      · exact scalar_refines _ _ _ _
      · intro i _; exact schemeClauseDense_refines _ _ _ _ _ _ _
    · rintro ⟨i,b⟩ _; exact schemeLinearDense_refines _ _ _ _ _ _ _
  · exact h

/-- Produce exactly the bounded contraction table consumed by the readout.
Fold cluster factors as they are generated; do not materialize a list of
dense factor tables or a serialized contraction polynomial. -/
def schemeContractTable (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Array Int :=
  let selected := s.incidences.zip selection
  (List.range s.colors).foldl (fun acc color =>
    scatter cap axis acc (schemeClusterDense s eta gamma axis cap color selected))
    (scalarArray cap axis s.width 1)

theorem schemeContractTable_refines (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) :
    Refines cap axis (schemeContractTable s eta gamma axis cap selection)
      (product s.width ((List.range s.colors).map fun color =>
        schemeClusterSum s eta gamma axis color (s.incidences.zip selection))) := by
  have h := product_refines cap axis s.width (List.range s.colors)
    (fun color => schemeClusterDense s eta gamma axis cap color (s.incidences.zip selection))
    (fun color => schemeClusterSum s eta gamma axis color (s.incidences.zip selection))
    (by
      intro color _
      exact schemeClusterDense_refines s eta gamma axis cap color (s.incidences.zip selection))
  simpa only [schemeContractTable,productArray,List.foldl_map] using h

def schemeContractDense (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  ownedTable cap axis (arrayTable cap axis (schemeContractTable s eta gamma axis cap selection))

theorem schemeContractDense_eq (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : schemeContractDense s eta gamma axis cap selection = schemeContract s eta gamma axis cap selection := by
  unfold schemeContractDense schemeContract
  rw [(schemeContractTable_refines s eta gamma axis cap selection).2,dense_owned]
  rfl

/-- Actual dense geographic count: each contraction contributes directly
    to the signed accumulator, with no sparse polynomial or batch stream. -/
def countWithSchemeDense (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s cap (schemeContractDense s)

theorem countWithSchemeDense_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeDense s cap = countWithScheme s cap := by
  have h : schemeContractDense s = schemeContract s := by
    funext eta gamma axis c mask
    exact schemeContractDense_eq s eta gamma axis c mask
  exact congrArg (countWithContraction s cap) h

/-- Small two-axis, two-color fixture with signed collisions, remote markers,
and an advice constant. The oracle is the unchanged sparse contraction. -/
private def fixture : Scheme Nat Unit where
  width := 2
  colors := 2
  variables := [[0,1],[1,0]]
  predicates := [[0,0]]
  incidences := [0,1]
  edge i := (0,i)
  positive i := i == 0
  terms i := [⟨i,2,[0,0]⟩,⟨i,-1,[0,0]⟩,⟨i,3,[1,0]⟩,⟨i,-2,[0,2]⟩]
  adviceConstant _ i := if i == 0 then -1 else 1
  domains := []
  unpack _ := ()
  localChecks _ _ _ _ _ := true
  advice _ := ()

#eval do
  for axis in List.range 2 do
    for cap in List.range 3 do
      for mask in words 2 do
        if schemeContractDense fixture () () axis cap mask != schemeContract fixture () () axis cap mask then
          throw (IO.userError "dense contraction differential fixture failed")
  for cap in List.range 3 do
    if countWithSchemeDense fixture cap != countWithScheme fixture cap then
      throw (IO.userError "dense count differential fixture failed")
  IO.println "24 direct dense contraction and 3 direct dense count fixtures passed"

#print axioms schemeLinearDense_refines
#print axioms schemeClauseDense_refines
#print axioms schemeClusterDense_refines
#print axioms schemeContractTable_refines
#print axioms schemeContractDense_eq
#print axioms countWithSchemeDense_eq
end GIR.Counting
