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

**Evidence boundary:** the recorded local replay covered 229 modules and reported only the foundational axioms `propext`, `Classical.choice`, and `Quot.sound` for the final theorem and named machine. The historical receipt identifies the original frozen closure. This integration includes that theorem and six additive source repairs for repository consumers; those six files differ from the original 229-blob manifest. The integrated revision requires its own clean hosted replay and independent mathematical review; neither is established by the historical receipt. See [the integration record](docs/verification/main-integration-review.md). See the [frozen proof record](docs/REVIEW.md#frozen-evidence) for hashes and replay details.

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
lake build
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
| Frozen specification and final acceptance | `research/contract/FrozenContract.lean`, `GIR/Complexity/Composition/FinalAcceptance.lean`, `GIR/Complexity/Composition/PolyTFinalTheorem.lean` (final closure) |
| Recovered compiler and mathematical support | `vendor/` |
| Manuscript, theorem correspondence and review | `blueprint/`, `docs/REVIEW.md` |

The original construction is credited to Mazor and Pass and the recovered proof support is attributed in [NOTICE](NOTICE). See [AGENTS.md](AGENTS.md) for contribution requirements. The project makes no claim of improved asymptotic rate or practical performance.
