import GIR.Counting.SchemeCounter
import GIR.Algebra.CoefficientScatter

/-! Outer contraction refinement. The existing factor generator and
advice/mask traversal remain unchanged. -/
namespace GIR.Counting
open GIR.Scheme GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.RobustRetrieval

/-- Use dense scatter for the actual cluster factor product and read only
its final owned block. The factor generator is still sparse. -/
def schemeContractDense (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) : Int :=
  let selected := s.incidences.zip selection
  let factors := (List.range s.colors).map fun color =>
    schemeClusterSum s eta gamma axis color selected
  ownedTable cap axis (arrayTable cap axis (scatterProduct cap axis s.width factors))

theorem schemeContractDense_eq (s : Scheme I H) (eta gamma : H) (axis cap : Nat)
    (selection : Mask) :
    schemeContractDense s eta gamma axis cap selection = schemeContract s eta gamma axis cap selection := by
  unfold schemeContractDense schemeContract
  rw [scatterProduct_owned]
  rfl

#print axioms schemeContractDense_eq
end GIR.Counting
