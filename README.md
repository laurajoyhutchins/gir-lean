# Geographic information retrieval in Lean

A formalization of Noam Mazor and Rafael Pass, [Counting from Geographic Information Retrieval: An Elementary Refutation of ETH](https://eccc.weizmann.ac.il/report/2026/347/) (ECCC TR26-347).

**Start with the [mathematical manuscript](blueprint/README.md) and the [independent reviewer guide](docs/REVIEW.md).** The paper develops the retrieval identity, geographic placement, marked-polynomial reconstruction, exact reductions, the growing-parameter resource bound and the final finite-machine theorem.

## Main result and qualification

The frozen proof closure locally replayed on 11 December 2026 contains the declaration

~~~lean
GIR.Complexity.PolyTFinalTheorem.theMachine_accepts :
  GIR.Contract.V1.Accepts GIR.Complexity.PolyTFinalTheorem.theMachine
~~~

It asserts one fixed finite Boolean-stack program that returns the exact model count of every finite CNF and, on all width-at-most-three CNFs with `n` declared variables and encoding length `L`, has worst-case time bounded by `C * (L+1)^d * 2^ceil(p*n/q)` for every positive rational rate `p/q`. The program is selected before the rate. This implies a deterministic subexponential 3-SAT decision algorithm if the formalization and machine-model correspondence are sound.

**Qualification status (11 December 2026):** the final acceptance theorem has passed both a local Lean kernel replay and hosted compilation. Full integrated-repository qualification remains pending; the acceptance branch is [PR #258](https://github.com/laurajoyhutchins/gir-lean/pull/258), not the previously qualified `main` revision.

| Evidence | Result |
| --- | --- |
| Local frozen proof replay | 229 source modules; final theorem and named machine depend only on `propext`, `Classical.choice`, and `Quot.sound`. |
| [Hosted build of the integrated theorem](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48850207126) | Final theorem and public `GIR` root compiled; the same three axioms were reported for the theorem and machine. The overall job failed in a legacy selector-loader module and later received a runner shutdown signal. |
| [Clean qualification after legacy loader removal](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48860166680) | In progress at the time of this record. The removal preserves the frozen acceptance contract, proof sources and fixture cases. |
| Independent mathematical review | Not yet established. |

**Evidence boundary:** six source blobs in the integrated branch differ from the original 229-blob local replay manifest. The local receipt is historical evidence, not an exact-head certificate for the integrated branch. The later selector-loader removal changes none of those 229 paths. See [the integration record](docs/verification/main-integration-review.md) and [the frozen proof record](docs/REVIEW.md#frozen-evidence).

The project distinguishes a kernel-checked theorem from full repository qualification and from independent validation of its mathematical specification and interpretation. It does not claim that external review has established a refutation of ETH.

The [independent execution-injection certificate (PR #267)](https://github.com/laurajoyhutchins/gir-lean/pull/267) is a separate candidate derivation of the runtime bound for the same machine, not an additional premise of the canonical theorem. It is not yet qualified and shares the underlying mathematical resource inequalities and certified lowering.

## Mathematical argument

1. Signed inclusion-exclusion gives linear retrieval with small advice and distant reads.
2. Balanced geographic placement makes retrieval two-local in each coordinate.
3. Expand marked clause polynomials, factor over local clusters, and reconstruct the count using first-eligible coefficient ownership.
4. Disjoint sparsification and occurrence copying reduce arbitrary width-three input to exact geographic leaves.
5. An explicit schedule in the original ambient dimension bounds preparation, dense ownership tables, cursor visits and all reachable states.
6. A certified polynomial-time compiler lowers the same counter to finite Boolean stacks; the final acceptance proof composes exact run witnesses with the actual step bound.

The wide-CNF fallback is used only outside width three. The reference count is a specification, not an oracle in the width-three computation.

## Build and verify

The repository pins Lean 4.34.1 and Mathlib. On an integrated source revision, install [elan](https://github.com/leanprover/elan), then run:

~~~sh
lake exe cache get
lake build GIR GIRTests
bash scripts/check.sh
~~~

For the frozen final theorem, use the specific replay and axiom-audit procedure in [docs/REVIEW.md](docs/REVIEW.md). A successful build of an older public root does not qualify the newer frozen closure.

To build the manuscript and its dependency graph, see [blueprint/README.md](blueprint/README.md).

## Source map

| Area | Source |
| --- | --- |
| Boolean semantics and counting | `GIR/CNF/`, `GIR/Foundations/` |
| Signed retrieval and placement | `GIR/RobustRetrieval/`, `GIR/Geography/` |
| Scheme validity and marked counting | `GIR/Scheme/`, `GIR/Counting/`, `GIR/Algebra/` |
| Count-preserving reductions | `GIR/SAT/`, `GIR/Results/` |
| Schedule, physical dimensions, typed counter and lowering | `GIR/Complexity/` (final closure) |
| Frozen specification and final acceptance | `research/contract/FrozenContract.lean`, `research/contract/FinalAcceptance.lean`, `GIR/Complexity/Composition/PolyTFinalTheorem.lean` (final closure) |
| Recovered compiler and mathematical support | `vendor/` |
| Manuscript, theorem correspondence and review | `blueprint/`, `docs/REVIEW.md` |

The original construction is credited to Mazor and Pass and the recovered proof support is attributed in [NOTICE](NOTICE). See [AGENTS.md](AGENTS.md) for contribution requirements. The project makes no claim of improved asymptotic rate or practical performance.
