# Geographic Information Retrieval in Lean

**Laura Hutchins · Independent research**

A Lean 4 formalization of the Mazor–Pass exact counting algorithm, establishing correctness and uniform subexponential complexity in a finite Boolean-stack machine model.

| Research resource | Start here |
| --- | --- |
| Mathematical paper | [Readable mathematical argument](blueprint/README.md) |
| Interactive proof blueprint | [Theorem dependency graph and build instructions](blueprint/README.md#build) |
| Formal verification | [Final theorem](GIR/Complexity/Composition/PolyTFinalTheorem.lean) · [Exact contract](GIR/Contract/Specification.lean) · [Qualification receipt](docs/verification/hosted-acceptance-qualification.md) · [Reviewer guide](docs/REVIEW.md) |
| Source code | [Reproducible Lean development](#build-and-verify) · [source map](#source-map) |

The [research website](https://laurajoyhutchins.github.io/gir-lean/) provides the rendered paper and interactive proof blueprint when deployed. The mathematical blueprint workflow also produces PDF and HTML artifacts.

The original algorithm is due to Noam Mazor and Rafael Pass, [Counting from Geographic Information Retrieval: An Elementary Refutation of ETH](https://eccc.weizmann.ac.il/report/2026/347/) (ECCC TR26-347).

## Main theorem

The canonical proof was locally replayed and fully qualified in hosted CI on 11 December 2026, then merged into `main` in [PR #258](https://github.com/laurajoyhutchins/gir-lean/pull/258). The [principal declaration](GIR/Complexity/Composition/PolyTFinalTheorem.lean) states the existence result directly (using the frozen contract namespace):

~~~lean
theorem exists_subexponential_countSAT :
    ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3
~~~

Its fully qualified name is `GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT`. The witness is `theMachine`, with correctness and uniform complexity certified by `theMachine_accepts`. The existential theorem is a direct consequence of that previously qualified witness; the historical qualification below applies to the earlier named-machine theorem, not a new replay of this declaration.

The [acceptance contract](GIR/Contract/Specification.lean) asserts one fixed finite Boolean-stack program that returns the exact model count of every finite CNF and, on all width-at-most-three CNFs with `n` declared variables and encoding length `L`, has worst-case time bounded by `C * (L+1)^d * 2^ceil(p*n/q)` for every positive rational rate `p/q`. The program is selected before the rate. The current contract keeps ambient and structural counts unary, and uses self-delimiting binary literal indices. This implies a deterministic subexponential 3-SAT decision algorithm if the formalization and machine-model correspondence are sound.

**Hosted qualification complete:** [run 48871607288](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607288) rebuilt and freshly replayed 449 modules, audited 7,963 repository declarations, checked 10,621 transitive axiom reports and verified 40 blueprint declaration links. Both the named machine and the acceptance theorem depend only on `propext`, `Classical.choice`, and `Quot.sound`. The [merged commit](https://github.com/laurajoyhutchins/gir-lean/commit/16f57c481d212935cb32f63f94a044aa1887599e) has exactly the source tree tested by CI. All four qualification workflows passed.

**Evidence boundary:** the earlier local receipt covered 229 modules; six integrated source blobs differ from that historical manifest. The later hosted replay qualifies the integrated tree rather than rewriting the historical receipt. The hosted receipt is historical evidence for its exact tested tree; subsequent refactors and the binary-index encoding require their own current-tree qualification. Independent external mathematical review, including statement and machine-model correspondence, remains outstanding. See the [hosted receipt](docs/verification/hosted-acceptance-qualification.md) and [reviewer guide](docs/REVIEW.md).

## Research status

| Milestone | Status |
| --- | --- |
| Exact counting and uniform operational complexity formalization | Complete |
| Hosted kernel replay and axiom audit | Complete |
| Canonical source integration | Complete |
| Independent external mathematical review and reproduction | Outstanding |
| Concrete finite-machine extraction and benchmarking | Optional future work |

The formal theorem is complete under the stated contract; the conventional ETH consequence still warrants external scrutiny of the mathematical specification and machine-model correspondence. The internal [completion ledger](docs/milestones/complexity-completion.md) tracks evidence and dependencies separately. The [dense-input information obstruction](docs/milestones/dense-input-information-obstruction.md) is a written research note, not an additional kernel-certified theorem.

## Contribution and proof structure

Mazor and Pass supply the original construction. This work integrates its geographic retrieval and counting argument with an explicit growing-parameter schedule, actual typed counter execution and certified finite-machine lowering, proving both exactness and the uniform bound for the same program. It reuses the cited counting-sparsification and generic compiler developments, rather than claiming a new counting algorithm or a better asymptotic rate.

## Mathematical argument

1. Signed inclusion-exclusion gives linear retrieval with small advice and distant reads.
2. Balanced geographic placement makes retrieval two-local in each coordinate.
3. Expand marked clause polynomials, factor over local clusters, and reconstruct the count using first-eligible coefficient ownership.
4. Disjoint sparsification and occurrence copying reduce arbitrary width-three input to exact geographic leaves.
5. An explicit schedule in the original ambient dimension bounds preparation, dense ownership tables, cursor visits and all reachable states.
6. A certified polynomial-time compiler lowers the same counter to finite Boolean stacks; the final acceptance proof composes exact run witnesses with the actual step bound.

The wide-CNF fallback is used only outside width three. The reference count is a specification, not an oracle in the width-three computation.

## Build and verify

The repository pins Lean 4.36.0 and the matching Mathlib release. Historical qualification receipts retain their original toolchain; this upgrade requires its own clean build and kernel replay. On an integrated source revision, install [elan](https://github.com/leanprover/elan), then run:

~~~sh
lake exe cache get
lake build
python3 scripts/verify.py replay
~~~

For a fresh replay of the complete integrated source tree, run `python3 scripts/verify.py replay` after building the pinned package. The [reviewer guide](docs/REVIEW.md) distinguishes the historical local replay from the hosted qualification and explains independent reproduction.

To build the manuscript and its dependency graph, see [blueprint/README.md](blueprint/README.md).

## Source map

| Area | Source |
| --- | --- |
| Boolean semantics and counting | `GIR/CNF/`, `GIR/Foundations/` |
| Signed retrieval and placement | `GIR/RobustRetrieval/`, `GIR/Geography/` |
| Scheme validity and marked counting | `GIR/Scheme/`, `GIR/Counting/`, `GIR/Algebra/` |
| Count-preserving reductions | `GIR/SAT/` |
| Schedule, physical dimensions, typed counter and lowering | `GIR/Complexity/` (final closure) |
| Frozen specification and final acceptance | `GIR/Contract/Specification.lean`, `GIR/Complexity/Composition/Acceptance.lean`, `GIR/Complexity/Composition/PolyTFinalTheorem.lean` (final closure) |
| Recovered compiler and mathematical support | `vendor/` |
| Manuscript, theorem correspondence and review | `blueprint/`, `docs/REVIEW.md` |

## Attribution and citation

The geographic information retrieval algorithm is due to **Noam Mazor and Rafael Pass**, [*Counting from Geographic Information Retrieval: An Elementary Refutation of ETH*](https://eccc.weizmann.ac.il/report/2026/347/), ECCC TR26-347, 25 November 2026. This independent formalization does not claim priority for their construction.

**Mathematical foundations.** Our exact sparsification reduction follows the counting version developed by **Holger Dell, Thore Husfeldt, Dániel Marx, Nina Taslaman and Martin Wahlén** ([2014, Appendix A of the preprint](https://arxiv.org/abs/1206.1775)), building on the sparsification lemma of [Impagliazzo, Paturi and Zane (2001)](https://doi.org/10.1006/jcss.2001.1774). The ETH formulation is credited to [Impagliazzo and Paturi (2001)](https://doi.org/10.1006/jcss.2000.1727). The intellectual background of GIR includes [Birk and Kol (1998)](https://doi.org/10.1109/INFCOM.1998.662940), [Bar-Yossef, Birk, Jayram and Kol (2006)](https://research.google/pubs/index-coding-with-side-information/), and [Haviv (2018)](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2018.13); these are related-work citations, not extra assumptions of the formal theorem.

The proof also builds on Lean developments released by **OpenAI** ([openai/math](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Algorithms/SubexponentialSAT), exact disjoint counting sparsification and related arithmetic/resource infrastructure) and **Anthropic** ([anthropics/formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth), notably the `PolyT` certified polynomial-time compilation, `Stepped` execution model and Turing-machine lowering infrastructure used in the frozen acceptance proof). We thank [Leonardo de Moura and Sebastian Ullrich (Lean 4, 2021)](https://doi.org/10.1007/978-3-030-79876-5_37) and [the mathlib Community (2020)](https://doi.org/10.1145/3372885.3373824) for the foundational verification tools.

Please cite the original paper, the upstream formalizations where relevant, and this repository for its GIR-specific formalization. See [CITATION.cff](CITATION.cff), [NOTICE](NOTICE), [OpenAI source provenance](vendor/SOURCES.json), and [Anthropic source provenance](vendor/anthropic/SOURCES.json) for precise credits and licensing.

### AI-assisted research

Laura Hutchins is an electrical engineer and mathematics hobbyist. Recent advances in AI-assisted mathematics using Lean prompted her to try formal mathematical research herself. A particular inspiration was [Levent Alpöge's work with Claude on the Riemann hypothesis and its Dirichlet generalization](https://alpo.ge/remark.pdf), announced on 20 November 2026 with a Lean formalization. That work is credited as inspiration, not a mathematical dependency of GIR.

Hutchins conducted this research with substantial assistance from **OpenAI's GPT models**, the primary AI tools used for mathematical exploration, proof development, Lean implementation, debugging and documentation. **Anthropic's Claude Opus 5.5** provided supplementary feedback, critical examination of proposed arguments and cross-checking of mathematical ideas.

These contributions are separate from the reuse of the labs' published Lean developments. Model-generated feedback is not independent mathematical verification: formal proof checking is performed by Lean's kernel, and independent review of the statements, modeling choices and complexity interpretation remains necessary. The author is responsible for the research claims and their presentation.

See [AGENTS.md](AGENTS.md) for contribution requirements. The project makes no claim of improved asymptotic rate or practical performance.
