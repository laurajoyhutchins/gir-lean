import GIR

/-! §5: robust retrieval and geographic construction.
Paper-facing references only; original semantic declarations remain authoritative.
A suffix names the established component, not the entire paper statement.
See blueprint/mazor-pass.md for the scope and remaining obligations. -/
namespace GIR.Papers.MazorPass2026

theorem theorem8_recovery := @GIR.Linear.recover_linear

theorem theorem8_distance := @GIR.RobustRetrieval.parameters_far

theorem theorem8_budget := @GIR.RobustRetrieval.universal_budget

theorem section5_1_placement := @GIR.Geography.place_collision_free

theorem section5_1_capacity := @GIR.Geography.place_copies_bound

theorem section5_1_balance := @GIR.Geography.fullAddress_count_ceil

theorem section5_1_predicateBalance := @GIR.Geography.pred_type_scaled_bound

theorem section5_1_load := @GIR.Geography.edge_pair_load_bound

theorem section5_1_correctness := @GIR.Geography.scheduled_scheme_valid

end GIR.Papers.MazorPass2026
