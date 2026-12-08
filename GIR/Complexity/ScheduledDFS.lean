import GIR.Complexity.UniformTerminalDensity
import GIR.Complexity.Operational

/-! D01: the sharp visit bound for the same measured native DFS loop
that returns the exact count. The normalized initial frame and a real
leaf command's contract remain explicit. No reference traversal or
precomputed visit count enters the executable. -/
namespace GIR.Complexity.ScheduledDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit

/-- Sum the four actual native loop space obligations. The leaf may need
a larger bound; no space assumption about the leaf is discharged here. -/
def outerSpace (n clauses thresholdLength : Nat) : Nat :=
  let B := SparseCountProgram.formulaBound n 3
  let P := SparseDFSBoundarySpace.frontierBound B (clauses * 3)
  (n + 1 + P + 11 * B + 13) +
  ((SparsePriorityProgram.Selector.selectorCoefficient 3 + 24) *
    (B + thresholdLength + 1)^4) +
  (P + (n + 1) + 620001 * (4 * B + 3)^2) +
  100 * (n + 1)

/-- Terminal admission is attached to the actual raw physical formula,
not a separately chosen canonical serialization of its finite set. -/
theorem terminal_density :
    ∃ C : Nat, ∀ n (F : RawCNF n), Valid 3 F →
      SparsePriority.select (ExecCNF.formulaSet F) (scheduleThreshold n) = none →
      (GIR.Reduction.reduce n (GIR.Sparsification.toGIR F)).n ≤
        C * (scheduleScale n)^4 * n := by
  obtain ⟨C, hC⟩ := uniform_terminal_density
  exact ⟨C, fun n F hv ht =>
    hC n F hv.literal_nodup hv.clause_nodup hv.width ht⟩

/-- One measured loop, with its actual transition history and sharp
reciprocal-rate visit bound. The threshold word must be the output of
the scheduled parameter setup, not an arbitrary rate-dependent oracle.
The four structural space premises of normalized_loop are replaced by
one explicit numerical allowance. -/
theorem execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hb : Boundary threshold
      ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ d)
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (d.stacks 267) = n)
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hambientLength : (d.stacks 267).length ≤ n + 1)
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ visits *
        (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          threshold.length leafTime bound + 1) + 1 ∧
      BoundedEval (loop 3 leaf) t d e bound ∧
      Boundary (n := n) threshold ⟨[], rawCount F⟩ e ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize SAT.Literal.negate F, 0⟩], 0⟩ ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  have hM : 2 ≤ BinaryArithmetic.toNat threshold :=
    hthreshold.symm ▸ scheduleThreshold_ge n
  simp only [outerSpace] at houter
  obtain ⟨visits, t, e, ht, he, hfinal, htrace⟩ :=
    DFSNative.normalized_loop 3 threshold leaf F d leafTime parameterBound bound
      (by decide) hM hwidth hb hdimension hambient hparameterLength hambientLength
      hbound (by omega) (by omega) (by omega) (by omega) hleaf
  rw [hthreshold] at htrace
  have hs : 0 < scheduleScale n := by have := scheduleScale_ge n; omega
  have hv := Valid.normalize F hwidth
  have hsharp := DFSCompletedTree.completed_visits_reciprocal
    3 (scheduleScale n) (by decide) hs hv htrace
  exact ⟨visits, t, e, ht, he, hfinal, htrace, hsharp⟩

#print axioms terminal_density
#print axioms execution
end GIR.Complexity.ScheduledDFS
