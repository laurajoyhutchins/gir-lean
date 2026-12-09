import GIR.Complexity.Machine.LeafPreparation
import GIR.Complexity.Asymptotics.LeafBudgetArithmetic

namespace GIR.Complexity.LeafMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.SAT.Occurrence

/-- A single width-three bound suffices for every normalized leaf,
without enumerating those leaves or relying on terminal density for
the polynomial-time preparation itself. -/
def inputBudget (n : Nat) : Nat := n+1+SparseCountProgram.formulaBound n 3
def preparationBudget (n : Nat) : Nat := LeafBudgetArithmetic.reductionCost (inputBudget n)

theorem normalized_input_bound_of_raw {n : Nat} (F : RawCNF n) (hw : ∀ C ∈ F, C.length ≤ 3)
    (hl : ∀ C ∈ F, C.Nodup) (hc : (F.map ExecCNF.clauseSet).Nodup) :
    LeafReduction.inputLength F ≤ inputBudget n ∧ (reduce n (source F)).n ≤ inputBudget n := by
  have hb := SparseCountProgram.encodeBody_length_le F 3 hl hc (formulaSet_width_le F hw)
  have hm := OccurrenceProducer.rawBody_counts_le F
  rw [← LeafReduction.rawBody_eq F] at hm
  have hdim : (reduce n (source F)).n = F.flatten.length := by
    change ((F.map (List.map fun l => (l.variable.val,l.positive))).flatten.map Prod.fst).length = F.flatten.length
    rw [List.length_map, ← List.map_flatten, List.length_map]
  rw [hdim]
  unfold LeafReduction.inputLength inputBudget
  rw [Encoding.length_encodeNat]
  omega

#print axioms normalized_input_bound_of_raw
end GIR.Complexity.LeafMultiplicity
