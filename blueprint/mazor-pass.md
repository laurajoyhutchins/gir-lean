# Frozen proof update

The correspondence below is the historical component-level index. The frozen 11 December 2026 local acceptance theorem closes the final uniform exact-counting contract for one fixed machine; see [the reviewer guide](../docs/REVIEW.md) and the manuscript's complexity chapter for the actual schedule and formal source map. The historical open classifications do not assert unresolved premises in the frozen theorem, nor does the frozen acceptance imply literal equivalence to every numbered statement or Remark 9 of the source paper. The final schedule is independently specified and analyzed.

# Mazor–Pass paper correspondence

Source: [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/), manuscript dated 25 November 2026. Initial semantic baseline: `2287b9b6ce0d56de707248a6ebf08b0cb157e546`. This ledger is a reader-facing index, not a proof of statement equivalence. The paper's order does not control the core mathematical dependency graph.

The tables link paper references directly to existing semantic Lean declarations. No additional Lean namespace or theorem aliases are needed.

Status vocabulary: **direct** means an independently reviewed equivalent statement; **derived** means a proved composition with an independently matched statement; **component** means a related formal result with an explicitly narrower or differently formulated contract; **open** means the paper-facing statement has not been established here. This initial index conservatively classifies references as components until statement equivalence is reviewed. The suffixes deliberately prevent a component from masquerading as an entire numbered theorem.

## §1: bounded-occurrence counting (functional component only).

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| Theorem 1 (exactness) | `GIR.Counting.countGeographicScheduled_eq_some_oracle` | component |

## §2: warm-up geographic counting (generalized components; no separate specialization theorem).

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| §2.1 (marked degree) | `GIR.Counting.markedReference_degreeBounds` | component |
| Claim 2 (expansion component) | `GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked` | component |
| Fact 3 (product expansion component) | `GIR.Counting.observe_product_expansion` | component |
| Remark 4 (weighted contraction) | `GIR.Counting.schemeContract_cartesian` | component |
| §2.3 (factorization component) | `GIR.Counting.schemeContract_cartesian` | component |
| §2.4 (ownership) | `GIR.Algebra.sum_ownerFilters_eq_atOne` | component |

## §3: geographic retrieval specification and functional certification.

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| Definition 5 (balance) | `GIR.Geography.place_cluster_bound` | component |
| Definition 5 (advice locality) | `GIR.Geography.scheduled_checks_congr` | component |
| Definition 5 (decoder locality) | `GIR.Counting.finite_remote_linear` | component |
| Theorem 6 (functional) | `GIR.Geography.scheduled_scheme_valid` | component |
| Definition 5 (counting contract) | `GIR.Scheme.SchemeValid` | component |

## §4: advice, marking, expansion, contraction and coefficient reconstruction.

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| §4.1 (advice elimination) | `GIR.Counting.schemeContract_sum_advice_eq_genuineAssignmentSum` | component |
| Equation 9 (marked decoder) | `GIR.Counting.markedDecoder_full` | component |
| Equation 10 (axis independence) | `GIR.Counting.markedReference_equiv_of_axis` | component |
| §4.2 (degree) | `GIR.Counting.markedReference_degreeBounds` | component |
| §4.2 (satisfaction) | `GIR.Counting.markedReference_atOne_eq_satisfactionIndicator` | component |
| §4.3 (split sound) | `GIR.Geography.scheduled_split_sound` | component |
| §4.3 (split unique) | `GIR.Geography.scheduled_split_unique` | component |
| §4.3 (advice enumeration) | `GIR.Counting.foldChoices_from_empty` | component |
| §4.4 (expansion) | `GIR.Counting.MarkedExpansion.markedReference_equiv_sum_globalUnchecked` | component |
| §4.4 (truncation) | `GIR.Counting.foldMasks_schemeContract_eq_fullSum` | component |
| §4.5 (factorization) | `GIR.Counting.schemeContract_cartesian` | component |
| §4.5 (ownership) | `GIR.Algebra.sum_ownedSum_eq_atOne_of_polyEq` | component |
| §4.5 (reconstruction) | `GIR.Counting.markedReference_recover` | component |
| §4.5 (exactness) | `GIR.Counting.countWithScheme_eq_modelCount` | component |
| §4.5 (nonnegative) | `GIR.Counting.countWithScheme_nonnegative` | component |

## §5: robust retrieval and geographic construction.

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| Theorem 8 (recovery) | `GIR.Linear.recover_linear` | component |
| Theorem 8 (distance) | `GIR.RobustRetrieval.parameters_far` | component |
| Theorem 8 (budget) | `GIR.RobustRetrieval.universal_budget` | component |
| §5.1 (placement) | `GIR.Geography.place_collision_free` | component |
| §5.1 (capacity) | `GIR.Geography.place_copies_bound` | component |
| §5.1 (balance) | `GIR.Geography.fullAddress_count_ceil` | component |
| §5.1 (predicate balance) | `GIR.Geography.pred_type_scaled_bound` | component |
| §5.1 (load) | `GIR.Geography.edge_pair_load_bound` | component |
| §5.1 (correctness) | `GIR.Geography.scheduled_scheme_valid` | component |

## §6: occurrence reduction and SAT (no time claim).

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| Lemma 10 (functional) | `GIR.SAT.Occurrence.occurrence_reduction_correct` | component |
| Lemma 10 (degree) | `GIR.SAT.Occurrence.reduce_degree_le` | component |
| Lemma 10 (size) | `GIR.SAT.Occurrence.reduce_variable_count` | component |
| Lemma 10 (multiplicity) | `GIR.SAT.Occurrence.oracle_eq_unusedFactor_mul_reducedOracle` | component |
| Corollary 11 (exactness) | `GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle` | component |

## Appendix A: count-preserving sparsification, terminal contract and visit bound.

| Paper reference | Semantic declaration | Status |
| --- | --- | --- |
| Lemma 13 (exact counting) | `GIR.SAT.Sparsification.countWithSparsification_eq_some_rawCount` | component |
| Lemma 13 (terminal) | `GIR.SAT.Sparsification.canonical_terminal_contract` | component |
| Lemma 13 (visits) | `GIR.SAT.Sparsification.countWithSparsification_finished_visit_bound` | component |

## Unclosed paper-facing obligations

| Reference | Status | Required work |
| --- | --- | --- |
| §2.1–2.5, Claim 2, Fact 3, Remark 4 | open as standalone warm-up | Specialize the generic CNF counting framework to the paper's warm-up placement and predicate domain; separately match runtime. |
| Definition 5 | component | Match the full finite scheme, individual distance, advice-bit budget, balance and uniform polynomial construction. SchemeValid is the counting-facing aggregate contract. |
| Eq. 6 | component | Match the exact affine decoder and its coefficients, not just recovery at one. |
| Theorem 6 | open as full paper theorem | Compose functional certification, admission for the intended graph domain and construction costs. |
| §4.1–4.5, Eq. 7–12 | component | Compare individual fibre, polynomial and contraction signatures against the printed equations. Equation 9/10 entries index related results, not literal equality with the printed expressions; the local/remote split in Eq. 11 and full selected expansion in Eq. 12 still need separately matched statements. |
| §4.6 / Theorem 1 | open | Prove fixed-rate operational cost; then separately prove one computable schedule and the uniform bit-time theorem on the same executable. |
| Definition 7 / Theorem 8 | component | Compose the address map, explicit linear decoder, distance and budget into the paper's existential scheme statement. Keep rational parameter restriction explicit. |
| Remark 9 | open | Instantiate growing-parameter construction overhead; do not infer a uniform theorem from fixed-parameter constants. |
| Lemma 10 | component | Structural and count-preservation proofs include a multiplier for unused variables; polynomial-time realization and input conventions must be matched. |
| Corollary 11 | open as time theorem | Combine occurrence reduction, multiplicity and Theorem 1 with the clause-count size bound. |
| Lemma 13 | component | Exact disjoint counting and visit bounds are not the entire output/time contract of the paper's disjunctive sparsification lemma. |
| Corollary 12 | open | Compose qualified sparsification and clause-count time with uniform decision semantics. |

## Qualification

The linked declarations are qualified through the normal repository kernel checks and axiom audit (`bash scripts/check.sh`). This reader-facing index does not add proof obligations or claim equivalence to an English-language paper statement. No new complexity theorem or ETH consequence is asserted.
