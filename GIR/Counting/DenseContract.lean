import GIR.Counting.PolynomialInterpretation
import GIR.Algebra.CoefficientScatter

/-! Dense array specialization of the single marked construction. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.RobustRetrieval

/-- Named cluster entry point used by the dense producer mass bound. -/
def schemeClusterDense (s : Scheme I H) (eta gamma : H) (axis cap color : Nat)
    (selected : List (I × Bool)) : Array Int :=
  clusterWith (denseArrayAlgebra cap axis) s eta gamma axis color selected

theorem schemeClusterDense_refines (s : Scheme I H) (eta gamma : H) (axis cap color : Nat)
    (selected : List (I × Bool)) :
    Refines cap axis (schemeClusterDense s eta gamma axis cap color selected)
      (schemeClusterSum s eta gamma axis color selected) := by
  rw [← clusterWith_sparse]
  exact clusterWith_related (sparse_denseArray_interpretation cap axis)
    s eta gamma axis color selected

/-- Stream the cluster factors directly into the bounded ownership table.
The factor construction is still the common MarkedAlgebra specialization. -/
def schemeContractTable (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Array Int :=
  (List.range s.colors).foldl (fun acc color =>
    scatter cap axis acc (schemeClusterDense s eta gamma axis cap color
      (s.incidences.zip selection))) (scalarArray cap axis s.width 1)

theorem schemeContractTable_eq (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    schemeContractTable s eta gamma axis cap selection =
      contractionWith (denseArrayAlgebra cap axis) s eta gamma axis selection := by
  simp only [schemeContractTable, contractionWith, MarkedAlgebra.product,
    List.foldl_map, schemeClusterDense, denseArrayAlgebra]

theorem schemeContractTable_refines (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) :
    Refines cap axis (schemeContractTable s eta gamma axis cap selection)
      (contractionWith sparseAlgebra s eta gamma axis selection) := by
  rw [schemeContractTable_eq]
  exact contractionWith_related (sparse_denseArray_interpretation cap axis)
    s eta gamma axis selection

def schemeContractDense (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  ownedTable cap axis (arrayTable cap axis
    (schemeContractTable s eta gamma axis cap selection))

theorem schemeContractDense_eq (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : schemeContractDense s eta gamma axis cap selection =
      schemeContract s eta gamma axis cap selection := by
  unfold schemeContractDense
  rw [(schemeContractTable_refines s eta gamma axis cap selection).2,
    dense_owned, contractionWith_sparse]
  rfl

def countWithSchemeDense (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s (List.range s.width) cap
    (fun eta gamma axis mask => schemeContractDense s eta gamma axis cap mask)

theorem countWithSchemeDense_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeDense s cap = countWithScheme s cap := by
  exact countWithContraction_congr s (List.range s.width) cap _ _
    (fun eta gamma axis mask => schemeContractDense_eq s eta gamma axis cap mask)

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
  IO.println "24 direct dense contraction differential fixtures passed"

#print axioms schemeClusterDense_refines
#print axioms schemeContractTable_eq
#print axioms schemeContractTable_refines
#print axioms schemeContractDense_eq
#print axioms countWithSchemeDense_eq
end GIR.Counting
