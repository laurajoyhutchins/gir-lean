import GIR.Complexity.Asymptotics.PhysicalWordArithmetic
import GIR.Complexity.Composition.UniformTerminalDensity
import GIR.Complexity.Composition.VendoredOperationalContracts

namespace GIR.Complexity.PhysicalParameterWidths
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram BinaryArithmetic ParametersProgram

/-- Fixed-width normalized formula encoding has one absolute polynomial
bound, regardless of the size or multiplicity of the raw clause list. -/
theorem normalizedBody_polynomial (n : Nat) :
    SparseCountProgram.formulaBound n 3 ≤ 1000*(n+3)^4 := by
  exact PhysicalWordArithmetic.formula_three_le n

/-- Width bounds apply to the words actually returned by the finite
parameter-search program. No assumption of canonical binary representation
or inference of a length bound from numerical value alone is required.
The input schedule word must be produced by the separate measured prefix. -/
theorem threshold_execution_widths :
    ∃ K : Nat, ∀ n (s : List Bool),
      toNat s = scheduleScale n → s.length ≤ n+4 →
      ∃ t rf M B,
        Trace (SparseBudgetProgram.program 3) t
          (initial (SparseBudgetProgram.program 3) s)
          ((state rf (SparseBudgetProgram.outputWords s M B)).withPC none) ∧
        t ≤ K*(n+5)^3 ∧
        toNat M = scheduleThreshold n ∧
        toNat B = 4*toNat M^2 ∧
        M.length ≤ K*(n+5)^3 ∧ B.length ≤ K*(n+5)^3 ∧
        ∀ p c, p ≤ t →
          Trace (SparseBudgetProgram.program 3) p
            (initial (SparseBudgetProgram.program 3) s) c →
          dataBits c ≤ K*(n+5)^3 := by
  obtain ⟨K,hK⟩ := SparseBudgetProgram.program_execution_space 3 (by decide)
  refine ⟨K,?_⟩
  intro n s hs hlen
  have hpos : 0 < toNat s := by rw [hs]; have := scheduleScale_ge n; omega
  obtain ⟨t,rf,M,B,ht,hTime,hM,hB,hSpace⟩ := hK s hpos
  have hpoly := Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left (show s.length+1 ≤ n+5 by omega) 3)
  have hfin := (hSpace t _ le_rfl ht).trans hpoly
  have hlength (i : Fin 32) :
      ((state rf (SparseBudgetProgram.outputWords s M B)).stacks i).length ≤
        K*(n+5)^3 := by
    have hi : ((state rf (SparseBudgetProgram.outputWords s M B)).stacks i).length ≤
        stackBits (state rf (SparseBudgetProgram.outputWords s M B)).stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le
        (((state rf (SparseBudgetProgram.outputWords s M B)).stacks j).length))
        (Finset.mem_univ i)
    exact hi.trans hfin
  have hlenM := hlength (port 1)
  have hlenB := hlength (port 2)
  simp only [state_port] at hlenM hlenB
  have hm : toNat M = scheduleThreshold n := by
    simpa only [hs, scheduleThreshold] using hM
  refine ⟨t,rf,M,B,ht,hTime.trans hpoly,hm,hB,?_,?_,?_⟩
  · simpa [SparseBudgetProgram.outputWords] using hlenM
  · simpa [SparseBudgetProgram.outputWords] using hlenB
  · intro p c hp hc
    exact (hSpace p c hp hc).trans hpoly

#print axioms normalizedBody_polynomial
#print axioms threshold_execution_widths
end GIR.Complexity.PhysicalParameterWidths
