# Geographic information retrieval in Lean

A constructive formalization of Noam Mazor and Rafael Pass, [Counting from Geographic Information Retrieval: An Elementary Refutation of ETH](https://eccc.weizmann.ac.il/report/2026/347/) (ECCC TR26-347).

The research objective is a deterministic executable algorithm that counts satisfying assignments to a finite 3-CNF formula, with a proof of exactness and uniform worst-case subexponential bit complexity for the same computation.

**Status:** ongoing research. This project does not establish a refutation of the Exponential Time Hypothesis.

## Mathematics

The central argument has three stages:

1. Construct a robust retrieval scheme using constant-weight addresses and signed inclusion-exclusion.
2. Embed the variable-clause incidence graph geographically, obtaining a bounded-advice two-local retrieval scheme.
3. Count by factoring marked polynomials into independent cluster contributions and assigning each coefficient to its first qualifying coordinate.

The generic counting theorem (`countWithScheme_eq_modelCount`), concrete scheduled leaf theorem (`countGeographicScheduled_eq_some_oracle`), occurrence reduction, and exact disjoint sparsification are merged. The fixed-schedule total counter is kernel-qualified on #76; see [the formal correspondence ledger](blueprint/correspondence.md) for exact revisions. The remaining research target is a uniform operational bit-cost bound for the same executable. See [the proof roadmap](docs/ROADMAP.md) and [mathematical blueprint](blueprint/README.md).

## Build and verify

Install [elan](https://github.com/leanprover/elan). The repository pins Lean 4.34.1.

~~~sh
lake build
bash scripts/check.sh
~~~

The default build includes exact disjoint counting sparsification and its pinned proof support. Its only external mathematical library is pinned Mathlib (with its locked dependencies). The supporting research sources are checked in under `vendor/`; no checkout of another research repository is needed. Run `lake exe cache get` before the first build to obtain the optional Mathlib build cache. GitHub Actions checks the vendored sources and replays the kernel checks for the exact repository revision.

## Repository

- `GIR/Foundations/`, `GIR/Algebra/`, `GIR/CNF/`: finite objects and mathematical laws.
- `GIR/RobustRetrieval/`, `GIR/Geography/`: concrete retrieval constructions.
- `GIR/Scheme/`, `GIR/Counting/`: executable interface and generic counting argument.
- `GIR/SAT/`, `GIR/Results/`: exact counting sparsification, occurrence reduction and composition.
- `GIR/Papers/MazorPass2026/`: optional paper-order references; see [the paper correspondence index](blueprint/mazor-pass.md).
- `GIR/Complexity/`: quantitative traversal, parameter-selection and machine-resource contracts.
- `vendor/`: locally checked-in mathematical support, with immutable source identities and attribution.
- `GIRTests/`: executable differential fixtures.
- `docs/`: mathematical overview and open obligations.
- `experiments/`: independent finite computational checks, not universal proofs.
- `research/contract/`: candidate operational specification for the final algorithm.
- `scripts/`: reproducible verification.

Contributions should preserve theorem statements, avoid unproved axioms, and distinguish executable correctness from asymptotic cost. See [AGENTS.md](AGENTS.md). The mathematical construction is credited to Mazor and Pass; applicable software attribution is recorded in [NOTICE](NOTICE).
