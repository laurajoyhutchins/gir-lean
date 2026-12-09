import GIR

/-! §4: advice, marking, expansion, contraction and coefficient reconstruction.
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem section4_1_adviceElimination := @GIR.Counting.schemeContract_sum_advice_eq_genuineAssignmentSum

theorem equation9_markedDecoder := @GIR.Counting.markedDecoder_full

theorem equation10_axisIndependence := @GIR.Counting.markedReference_equiv_of_axis

theorem section4_2_degree := @GIR.Counting.markedReference_degreeBounds

theorem section4_2_satisfaction := @GIR.Counting.markedReference_atOne_eq_satisfactionIndicator

theorem section4_3_splitSound := @GIR.Geography.scheduled_split_sound

theorem section4_3_splitUnique := @GIR.Geography.scheduled_split_unique

theorem section4_3_adviceEnumeration := @GIR.Counting.foldChoices_from_empty

theorem section4_4_expansion := @GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked

theorem section4_4_truncation := @GIR.Counting.foldMasks_schemeContract_eq_fullSum

theorem section4_5_factorization := @GIR.Counting.schemeContract_cartesian

theorem section4_5_ownership := @GIR.Algebra.sum_ownedSum_eq_atOne_of_polyEq

theorem section4_5_reconstruction := @GIR.Counting.markedReference_recover

theorem section4_5_exactness := @GIR.Counting.countWithScheme_eq_modelCount

theorem section4_5_nonnegative := @GIR.Counting.countWithScheme_nonnegative

end GIR.Papers.MazorPass2026
