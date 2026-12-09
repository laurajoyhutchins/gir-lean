# Mazor–Pass paper correspondence

Source: [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/), manuscript dated 25 November 2026. Initial semantic baseline: `2287b9b6ce0d56de707248a6ebf08b0cb157e546`. This ledger is a reader-facing index, not a proof of statement equivalence. The paper's order does not control the core mathematical dependency graph.

Import `GIR.Papers.MazorPass2026.Argument` for 43 theorem references and one finite-contract abbreviation. The aliases preserve the exact Lean signatures, hypotheses and conclusions of their targets; none is a new mathematical proof. All names below are relative to `GIR.Papers.MazorPass2026`.

Status vocabulary: **direct** means an independently reviewed equivalent statement; **derived** means a proved composition with an independently matched statement; **component** means a related formal result with an explicitly narrower or differently formulated contract; **open** means the paper-facing statement has not been established here. This initial index conservatively classifies references as components until statement equivalence is reviewed. The suffixes deliberately prevent a component from masquerading as an entire numbered theorem.

## §1: bounded-occurrence counting (functional component only).

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `theorem1_exactness` | `GIR.Counting.countGeographicScheduled_eq_some_oracle` | component |

## §2: warm-up geographic counting (generalized components; no separate specialization theorem).

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `section2_1_markedDegree` | `GIR.Counting.markedReference_degreeBounds` | component |
| `claim2_expansionComponent` | `GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked` | component |
| `fact3_productExpansionComponent` | `GIR.Counting.observe_product_expansion` | component |
| `remark4_weightedContraction` | `GIR.Counting.schemeContract_cartesian` | component |
| `section2_3_factorizationComponent` | `GIR.Counting.schemeContract_cartesian` | component |
| `section2_4_ownership` | `GIR.Algebra.sum_ownerFilters_eq_atOne` | component |

## §3: geographic retrieval specification and functional certification.

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `definition5_balance` | `GIR.Geography.place_cluster_bound` | component |
| `definition5_adviceLocality` | `GIR.Geography.scheduled_checks_congr` | component |
| `definition5_decoderLocality` | `GIR.Counting.finite_remote_linear` | component |
| `theorem6_functional` | `GIR.Geography.scheduled_scheme_valid` | component |
| `definition5_countingContract` | `GIR.Scheme.SchemeValid` | component |

## §4: advice, marking, expansion, contraction and coefficient reconstruction.

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `section4_1_adviceElimination` | `GIR.Counting.schemeContract_sum_advice_eq_genuineAssignmentSum` | component |
| `equation9_markedDecoder` | `GIR.Counting.markedDecoder_full` | component |
| `equation10_axisIndependence` | `GIR.Counting.markedReference_equiv_of_axis` | component |
| `section4_2_degree` | `GIR.Counting.markedReference_degreeBounds` | component |
| `section4_2_satisfaction` | `GIR.Counting.markedReference_atOne_eq_satisfactionIndicator` | component |
| `section4_3_splitSound` | `GIR.Geography.scheduled_split_sound` | component |
| `section4_3_splitUnique` | `GIR.Geography.scheduled_split_unique` | component |
| `section4_3_adviceEnumeration` | `GIR.Counting.foldChoices_from_empty` | component |
| `section4_4_expansion` | `GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked` | component |
| `section4_4_truncation` | `GIR.Counting.foldMasks_schemeContract_eq_fullSum` | component |
| `section4_5_factorization` | `GIR.Counting.schemeContract_cartesian` | component |
| `section4_5_ownership` | `GIR.Algebra.sum_ownedSum_eq_atOne_of_polyEq` | component |
| `section4_5_reconstruction` | `GIR.Counting.markedReference_recover` | component |
| `section4_5_exactness` | `GIR.Counting.countWithScheme_eq_modelCount` | component |
| `section4_5_nonnegative` | `GIR.Counting.countWithScheme_nonnegative` | component |

## §5: robust retrieval and geographic construction.

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `theorem8_recovery` | `GIR.Linear.recover_linear` | component |
| `theorem8_distance` | `GIR.RobustRetrieval.parameters_far` | component |
| `theorem8_budget` | `GIR.RobustRetrieval.universal_budget` | component |
| `section5_1_placement` | `GIR.Geography.place_collision_free` | component |
| `section5_1_capacity` | `GIR.Geography.place_copies_bound` | component |
| `section5_1_balance` | `GIR.Geography.fullAddress_count_ceil` | component |
| `section5_1_predicateBalance` | `GIR.Geography.pred_type_scaled_bound` | component |
| `section5_1_load` | `GIR.Geography.edge_pair_load_bound` | component |
| `section5_1_correctness` | `GIR.Geography.scheduled_scheme_valid` | component |

## §6: occurrence reduction and SAT (no time claim).

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `lemma10_functional` | `GIR.SAT.Occurrence.occurrence_reduction_correct` | component |
| `lemma10_degree` | `GIR.SAT.Occurrence.reduce_degree_le` | component |
| `lemma10_size` | `GIR.SAT.Occurrence.reduce_variable_count` | component |
| `lemma10_multiplicity` | `GIR.SAT.Occurrence.oracle_eq_unusedFactor_mul_reducedOracle` | component |
| `corollary11_exactness` | `GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle` | component |

## Appendix A: count-preserving sparsification, terminal contract and visit bound.

| Paper-facing declaration | Semantic declaration | Status |
| --- | --- | --- |
| `lemma13_exactCounting` | `GIR.SAT.Sparsification.countWithSparsification_eq_some_rawCount` | component |
| `lemma13_terminal` | `GIR.SAT.Sparsification.canonical_terminal_contract` | component |
| `lemma13_visits` | `GIR.SAT.Sparsification.countWithSparsification_finished_visit_bound` | component |

## Unclosed paper-facing obligations

| Reference | Status | Required work |
| --- | --- | --- |
| §2.1–2.5, Claim 2, Fact 3, Remark 4 | open as standalone warm-up | Specialize the generic CNF counting framework to the paper's warm-up placement and predicate domain; separately match runtime. |
| Definition 5 | component | Match the full finite scheme, individual distance, advice-bit budget, balance and uniform polynomial construction. SchemeValid is the counting-facing aggregate contract. |
| Eq. 6 | component | Match the exact affine decoder and its coefficients, not just recovery at one. |
| Theorem 6 | open as full paper theorem | Compose functional certification, admission for the intended graph domain and construction costs. |
| §4.1–4.5, Eq. 7–12 | component | Compare individual fibre, polynomial and contraction signatures against the printed equations. Equation 9/10 aliases index related results, not literal equality with the printed expressions; the local/remote split in Eq. 11 and full selected expansion in Eq. 12 still need separately matched statements. |
| §4.6 / Theorem 1 | open | Prove fixed-rate operational cost; then separately prove one computable schedule and the uniform bit-time theorem on the same executable. |
| Definition 7 / Theorem 8 | component | Compose the address map, explicit linear decoder, distance and budget into the paper's existential scheme statement. Keep rational parameter restriction explicit. |
| Remark 9 | open | Instantiate growing-parameter construction overhead; do not infer a uniform theorem from fixed-parameter constants. |
| Lemma 10 | component | Structural and count-preservation proofs include a multiplier for unused variables; polynomial-time realization and input conventions must be matched. |
| Corollary 11 | open as time theorem | Combine occurrence reduction, multiplicity and Theorem 1 with the clause-count size bound. |
| Lemma 13 | component | Exact disjoint counting and visit bounds are not the entire output/time contract of the paper's disjunctive sparsification lemma. |
| Corollary 12 | open | Compose qualified sparsification and clause-count time with uniform decision semantics. |

## Qualification

Run `python3 scripts/check_dependencies.py` and `bash scripts/check.sh` after the normal dependency setup. The latter independently replays all paper modules and checks the transitive axiom allowlist. Core modules must never import Papers. Verification of a reference establishes signature preservation and axiom hygiene, not equivalence to an English-language paper statement. No new complexity theorem or ETH consequence is asserted.
