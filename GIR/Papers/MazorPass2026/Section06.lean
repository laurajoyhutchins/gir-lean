import GIR

/-! §6: occurrence reduction and SAT (no time claim).
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem lemma10_functional : _ := @GIR.SAT.Occurrence.occurrence_reduction_correct

theorem lemma10_degree : _ := @GIR.SAT.Occurrence.reduce_degree_le

theorem lemma10_size : _ := @GIR.SAT.Occurrence.reduce_variable_count

theorem lemma10_multiplicity : _ := @GIR.SAT.Occurrence.oracle_eq_unusedFactor_mul_reducedOracle

theorem corollary11_exactness : _ := @GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle

end GIR.Papers.MazorPass2026
