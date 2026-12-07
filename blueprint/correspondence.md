# Formal correspondence

Historical baseline snapshot: [main at 18590cf](https://github.com/laurajoyhutchins/gir-lean/commit/18590cf67e551d7fa8cc2ce6821629e543270e5b). This historical audit is retained as provenance; the current ledger below supersedes its status. The table distinguishes direct formal counterparts, component proofs, and open composition. No pending milestone branch is treated as merged evidence.

The kernel qualification run [47881255677](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47881255677) reported axioms for all 15 linked declarations; all used subsets of `propext`, `Classical.choice`, and `Quot.sound`. This is evidence for that snapshot, not a proof of statement equivalence. The declaration-link checker now runs after the existing Lake build, reusing the pinned toolchain and build rather than running a second Lean job.

| Mathematical node | Main declaration(s) | Scope |
| --- | --- | --- |
| Signed decoder exactness | GIR.Linear.recover_linear | Actual signed-fold decoder, equal-weight duplicate-free occupied masks; not the new closed-form coefficient formula. |
| Rational parameter guarantees | GIR.RobustRetrieval.universal_budget; GIR.RobustRetrieval.parameters_far | Compact checker and far-read inequality. |
| Cyclic balance | GIR.Embedding.fullAddress_count_ceil; GIR.Embedding.place_cluster_bound; GIR.Embedding.pred_type_scaled_bound | List/count formulation with the stated parameter hypotheses. |
| Endpoint-pair load | GIR.Embedding.edge_pair_load_bound; GIR.Embedding.occurring_types_bound | Weighted load and type count. |
| Allocation | GIR.Embedding.place_collision_free; GIR.Embedding.place_copies_bound | Collision freedom and occupied copy bound under validGraph. |
| Scheduled prepared scheme | GIR.Counting.scheduled_scheme | PreparedSchemeValid, not SchemeValid. |
| Cartesian traversal and decoding | GIR.Counting.foldChoices_from_empty; GIR.Counting.prepared_unpack_injective | Order and injectivity only, not the entire advice-fibre contract. |
| Cartesian expansion | GIR.Counting.schemeContract_cartesian | Algebraic expansion over local contributions; not global assignment correspondence. |
| Structural admission | GIR.Counting.scheduled_run_eq | Branch and gates; negative signed result still refuses. |

## Current qualification ledger

| Result | Lean declaration(s) | Status / receipt |
| --- | --- | --- |
| Full scheduled scheme contract | `GIR.Counting.scheduled_scheme_valid` | [#4 merged](https://github.com/laurajoyhutchins/gir-lean/pull/4) |
| Occurrence multiplicity and admission | `GIR.Reduction.occurrence_oracle_count_preserving`, `GIR.Reduction.reduce_validGraph` | [#7 merged](https://github.com/laurajoyhutchins/gir-lean/pull/7) |
| Common reference and recovery | `GIR.Counting.markedReference_axis_independent`, `GIR.Counting.markedReference_recover`, `GIR.Counting.countScheme_common_reference` | [#9 qualification](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47933066256), merged |
| Universal exactness | `GIR.Counting.countScheme_exact`, `GIR.Counting.countScheme_nonnegative`, `GIR.Counting.countScheme_toNat_exact` | [#9 qualification](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47933066256), merged |
| Scheduled geographic leaf | `GIR.Counting.scheduledRun_exact`, `GIR.Reduction.scheduledOccurrenceRun_exact` | [#11 qualification](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47933083672), merged |
| Exact sparsification and terminal contract | `GIR.Sparsification.scheduledSparseRun_exact`, `GIR.Sparsification.canonical_terminal_contract`, `GIR.Sparsification.scheduledSparseRun_finished_visit_bound` | Qualified in the #76 dependency closure; consolidation in [#10](https://github.com/laurajoyhutchins/gir-lean/pull/10) and [#68](https://github.com/laurajoyhutchins/gir-lean/pull/68) pending at this snapshot |
| Fixed-schedule exact counter | `GIR.Sparsification.uniformRun_exact`, `GIR.Sparsification.uniformCount_exact`, `GIR.Sparsification.uniformDecide_exact`, `GIR.Sparsification.uniform_visit_bound_le_fuel` | [#76 qualification](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47935122377), [cf0a570](https://github.com/laurajoyhutchins/gir-lean/commit/cf0a570c50aecfea257a9da7d92e755817826f81), integration pending at this snapshot |
| Uniform machine bit complexity | No final declaration | Open: [#8](https://github.com/laurajoyhutchins/gir-lean/pull/8), [#12](https://github.com/laurajoyhutchins/gir-lean/pull/12) |

The #9, #11 and #76 runs passed the build, independent kernel replay, differential fixtures and axiom qualification. Only standard foundational axioms are permitted: `propext`, `Classical.choice`, `Quot.sound`. Pending-branch names are not active LaTeX declaration links until integrated in the public import root. The final theorem must bound the bit cost of the same executable, including input reading, parameter/fuel computation, per-visit costs, allocation, integer arithmetic and machine realization.

The proof graph uses semantic labels independent of PR numbers. Declaration-link CI tests existence and axiom dependencies, not statement equivalence; prose must also be compared to exact Lean hypotheses.
