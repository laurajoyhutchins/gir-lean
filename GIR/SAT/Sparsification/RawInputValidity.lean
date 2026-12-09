import GIR.SAT.Sparsification.Bridge
import GIR.SAT.Reduction

namespace GIR.SAT.Sparsification
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
variable {n : Nat}

/-- The GIR input guard succeeds for typed width-three syntax.
Every literal is in the original declared ambient variable range. -/
theorem toGIR_validInput (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3) :
    GIR.SAT.Occurrence.validInput n (toGIR F) = true := by
  unfold GIR.SAT.Occurrence.validInput
  apply List.all_eq_true.mpr
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  rw [Bool.and_eq_true]
  constructor
  · simpa only [List.length_map, decide_eq_true_eq] using hw D hD
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    simpa only [decide_eq_true_eq] using v.variable.isLt

#print axioms toGIR_validInput
end GIR.SAT.Sparsification
