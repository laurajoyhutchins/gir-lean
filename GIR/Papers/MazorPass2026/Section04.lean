import GIR

/-! §4: advice, marking, expansion, contraction and coefficient reconstruction.
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem section4_1_adviceElimination : _ := @GIR.Counting.schemeContract_sum_advice_eq_genuineAssignmentSum

theorem equation9_markedDecoder : _ := @GIR.Counting.markedDecoder_full

theorem equation10_axisIndependence : _ := @GIR.Counting.markedReference_equiv_of_axis

theorem section4_2_degree : _ := @GIR.Counting.markedReference_degreeBounds

theorem section4_2_satisfaction : _ := @GIR.Counting.markedReference_atOne_eq_satisfactionIndicator

theorem section4_3_splitSound : _ := @GIR.Geography.scheduled_split_sound

theorem section4_3_splitUnique : _ := @GIR.Geography.scheduled_split_unique

theorem section4_3_adviceEnumeration : _ := @GIR.Counting.foldChoices_from_empty

theorem section4_4_expansion : _ := @GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked

theorem section4_4_truncation : _ := @GIR.Counting.foldMasks_schemeContract_eq_fullSum

theorem section4_5_factorization : _ := @GIR.Counting.schemeContract_cartesian

theorem section4_5_ownership : _ := @GIR.Algebra.sum_ownedSum_eq_atOne_of_polyEq

theorem section4_5_reconstruction : _ := @GIR.Counting.markedReference_recover

theorem section4_5_exactness : _ := @GIR.Counting.countWithScheme_eq_modelCount

theorem section4_5_nonnegative : _ := @GIR.Counting.countWithScheme_nonnegative

end GIR.Papers.MazorPass2026
