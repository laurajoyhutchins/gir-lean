# Formal correspondence

Source snapshot: [main at 18590cf](https://github.com/laurajoyhutchins/gir-lean/commit/18590cf67e551d7fa8cc2ce6821629e543270e5b). The blueprint branch incorporates this snapshot to avoid linking declarations from an incompatible module layout. The table distinguishes direct formal counterparts, component proofs, and open composition. No pending milestone branch is treated as merged evidence.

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

## Acceptance boundaries for milestone PRs

Partial proofs merged into milestone branches (rather than main) include [#13](https://github.com/laurajoyhutchins/gir-lean/pull/13) for canonical advice witnesses, [#14](https://github.com/laurajoyhutchins/gir-lean/pull/14) for assignment multiplicity, and [#15](https://github.com/laurajoyhutchins/gir-lean/pull/15) for owner existence. These are progress toward the interfaces below; they are not yet linked as main-branch declarations.

| Milestone | Required bridge to the written mathematics |
| --- | --- |
| [#4](https://github.com/laurajoyhutchins/gir-lean/pull/4) | Construct SchemeValid for the actual prepared view, including signed incidence permutation, indices and markers, local check congruence, domain uniqueness and sound/complete split witnesses. PreparedSchemeValid is a proved prerequisite, not a replacement. |
| [#5](https://github.com/laurajoyhutchins/gir-lean/pull/5) | Prove exhaustive coefficient ownership under the actual degree budget, and prove that the owned-sum observation respects exact coefficient projection. |
| [#6](https://github.com/laurajoyhutchins/gir-lean/pull/6) | Prove exact assignment multiplicity and remote-selection expansion; relate the concrete remote marker to the factored form without multiplying it twice. |
| [#7](https://github.com/laurajoyhutchins/gir-lean/pull/7) | Establish occurrence-copy bijection including isolated variables and exact size bounds. |
| [#8](https://github.com/laurajoyhutchins/gir-lean/pull/8) | Specify one operational cost model, prove effective bit-cost envelopes and qualify a uniform scheduler. |
| [#9](https://github.com/laurajoyhutchins/gir-lean/pull/9) | Compose generic correctness from SchemeValid with coefficientwise contraction and exact retrieval. |
| [#10](https://github.com/laurajoyhutchins/gir-lean/pull/10) | Disjoint counting sparsification with effective branch, size and time bounds. |
| [#11](https://github.com/laurajoyhutchins/gir-lean/pull/11) | Total correct concrete bounded-occurrence leaf: combine structural admission with a nonnegative exact signed count. |
| [#12](https://github.com/laurajoyhutchins/gir-lean/pull/12) | Single uniform exact general counter and conventional machine complexity bound; derive ETH consequence only after both hold for that computation. |

The proof graph has mathematical labels independent of PR numbers. The numbers here are coordination references only. Linked declarations must resolve after building the public import root. The checker requires a report for each linked declaration and rejects any axiom outside the explicit foundational allowlist; it does not prove that the LaTeX prose is equivalent to the Lean type. Full statement comparison and independent review remain necessary before marking a node with the leanok annotation.
