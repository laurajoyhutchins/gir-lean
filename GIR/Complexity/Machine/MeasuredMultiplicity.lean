import GIR.Complexity.Machine.MeasuredMultiplicityCore
import GIR.Complexity.Composition.UnusedHeaderBoundary

/-! Bind the actual two-program restoration trace to the occurrence
reducer's physical marker word. The source equality identifies the
unused count; it is not a machine instruction. -/
namespace GIR.Complexity.MeasuredMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence

abbrev Data := MeasuredMultiplicityCore.Data
abbrev Code := MeasuredMultiplicityCore.Code
abbrev cancel : Code := MeasuredMultiplicityCore.cancel
abbrev shift : Code := MeasuredMultiplicityCore.shift
abbrev command : Code := MeasuredMultiplicityCore.command

theorem execution (n : Nat) (f : GIR.CNF.Formula) (c : Nat)
    (d : Data) (a b : List Bool)
    (hv : validInput n f = true)
    (ha : d.stacks 0 = List.replicate n true ++ false :: a)
    (hb : d.stacks 1 = UnusedHeaderBoundary.markers n f ++ false :: b)
    (hc : d.stacks 2 = binaryNat c) :
    ∃ t e, t ≤ 6*n+14 ∧ Eval command t d e ∧
      e.stacks 0 = a ∧ e.stacks 1 = b ∧
      e.stacks 2 = binaryNat (2^(reduce n f).unused*c) := by
  have hpart := UnusedHeaderBoundary.markers_partition n f hv
  have hu : (UnusedHeaderBoundary.markers n f).length ≤ n := by omega
  have hsub : n - (UnusedHeaderBoundary.markers n f).length = (reduce n f).unused := by omega
  have hb' : d.stacks 1 = List.replicate (UnusedHeaderBoundary.markers n f).length true ++ false :: b :=
    hb.trans (by rw [← UnusedHeaderBoundary.markers_replicate n f])
  obtain ⟨t,e,ht,he,h0,h1,h2⟩ := MeasuredMultiplicityCore.execution n
    (UnusedHeaderBoundary.markers n f).length c d a b hu ha hb' hc
  rw [hsub] at h2
  exact ⟨t,e,ht,he,h0,h1,h2⟩

#print axioms execution
end GIR.Complexity.MeasuredMultiplicity
