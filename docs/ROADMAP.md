# Current research and qualification boundary

The frozen acceptance theorem was locally kernel-replayed on 11 December 2026. The remaining tasks are public source integration, independent fresh replay, semantic/complexity review and (separately) extraction/benchmarking. Read the [manuscript](../blueprint/README.md) and [reviewer guide](REVIEW.md). The roadmap below is retained as the historical decomposition of the work before the final local proof; its open labels are not current assertions about the frozen proof.

# Mathematical roadmap

The object of study is the exact model count of a finite Boolean formula with a declared number of variables, including variables that do not occur in any clause.

## 1. Robust retrieval (Theorem 8)

Construct constant-weight addresses, signed integer inclusion-exclusion recovery, bounded advice and executable codecs. Prove the decoder reconstructs the requested entry from actual advice and permitted reads.

## 2. Geographic retrieval (Theorem 6)

For an admissible incidence graph, construct balanced finite addresses, occupied copies and a two-local retrieval scheme. Establish finite dimensions, signed incidence multiplicity, exact recovery, marker distances, advice size and locality. Account for small instances without using a reference-count fallback.

## 3. Geographic counting

The counting argument should consume an abstract executable scheme, independently of its construction. Prove:

- Advice fibres and split-side checks enumerate each assignment with exactly the required multiplicity.
- Local assignments form an exact Cartesian decomposition of the global assignment space.
- Signed marked polynomial expansion and truncation preserve the relevant coefficients.
- First qualifying coordinate ownership partitions coefficients disjointly and exhaustively.
- The sum of owned coefficients equals the model count, and the executable result is nonnegative.

## 4. Reductions

Prove the occurrence-copy bijection, literal and clause preservation, size overhead and unused-variable multiplicity. Establish disjoint or otherwise count-preserving sparsification of arbitrary finite 3-CNF.

## 5. Uniform complexity

Choose one computable parameter schedule, bound preparation, advice enumeration, local assignment enumeration, polynomial arithmetic and representation costs, and connect them to a finite-alphabet operational model. Prove correctness, totality and uniform worst-case subexponential time for the same executable artifact.

## Qualification ledger

| Stage | Evidence and status |
| --- | --- |
| Robust retrieval and geographic certification | Merged; `scheduled_scheme_valid` (#4). |
| Universal exact counting | Merged; `countWithScheme_eq_modelCount` (#9). |
| Occurrence reduction | Merged; `oracle_eq_unusedFactor_mul_reducedOracle`, `reduce_validGraph` (#7). |
| Scheduled geographic leaf | Merged; `countGeographicScheduled_eq_some_oracle` (#11). |
| Disjoint counting sparsification | Exactness and terminal-size/visit bounds merged in #10. |
| One fixed-schedule exact counter | `uniformCount_exact`, qualified on #76, integration pending. |
| Uniform bit complexity | Open (#8/#12): operational correspondence, growing-parameter bounds and end-to-end machine time. |

See [the formal correspondence ledger](../blueprint/correspondence.md) for exact revisions. Functional totality and DFS visit bounds are not a bit-time theorem. No ETH consequence is asserted.
