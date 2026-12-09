import GIR

/-! §2: warm-up geographic counting (generalized components; no separate specialization theorem).
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem section2_1_markedDegree : _ := @GIR.Counting.markedReference_degreeBounds

theorem claim2_expansionComponent : _ := @GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked

theorem fact3_productExpansionComponent : _ := @GIR.Counting.observe_product_expansion

theorem remark4_weightedContraction : _ := @GIR.Counting.schemeContract_cartesian

theorem section2_3_factorizationComponent : _ := @GIR.Counting.schemeContract_cartesian

theorem section2_4_ownership : _ := @GIR.Algebra.sum_ownerFilters_eq_atOne

end GIR.Papers.MazorPass2026
