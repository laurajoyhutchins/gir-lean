import GIR

/-! Appendix A: count-preserving sparsification, terminal contract and visit bound.
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem lemma13_exactCounting : _ := @GIR.SAT.Sparsification.countWithSparsification_eq_some_rawCount

theorem lemma13_terminal : _ := @GIR.SAT.Sparsification.canonical_terminal_contract

theorem lemma13_visits : _ := @GIR.SAT.Sparsification.countWithSparsification_finished_visit_bound

end GIR.Papers.MazorPass2026
