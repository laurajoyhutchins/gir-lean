# Geographic information retrieval in Lean

Independent constructive formalization of Noam Mazor and Rafael Pass, [Counting from Geographic Information Retrieval: An Elementary Refutation of ETH](https://eccc.weizmann.ac.il/report/2026/347/) (ECCC TR26-347).

**Status: research in progress. ETH has not been refuted by this repository.**

The goal is one total executable exact #3SAT counter, correctness and a uniform worst-case subexponential bit-complexity bound for that same computation. Neither bounded fixtures nor finite algebraic identities establish the final theorem.

## Build

Pinned Lean 4.34.1; the current core is intentionally Mathlib-free. With elan installed:

```sh
lake build
bash scripts/check.sh
```

The check replays all core modules and the executable differential tests. GitHub Actions runs the same gates with a pinned toolchain archive. A successful historical upstream receipt is not a new-repository verification receipt.

## Layout

- `GIR/`: mathematical module hierarchy (Foundations, Algebra, CSP, RobustRetrieval, Geography, Counting, SAT, Results). Original blobs remain pinned in history.
- `GIRTests/`: executable differential fixtures.
- `docs/source/`: historical upstream qualification notes; links and paths may refer to the source repository.
- `evidence/source-import.json`: source commit, PR lineage and original Git blob IDs.
- `scripts/`: kernel replay and provenance checks.
- `docs/ROADMAP.md`: proof obligations and migration boundaries.

## Provenance

Imported from [eth-disproof-rust PR #543](https://github.com/laurajoyhutchins/eth-disproof-rust/pull/543), head [055c7a39b598](https://github.com/laurajoyhutchins/eth-disproof-rust/commit/055c7a39b5989f61ceef53f08246b8120e0f219e), including the stacked #531, #533–537 and #540–543 development. The original repo remains intact; this is a source-pinned snapshot, not a Git history rewrite or a claim that open PRs have merged.

Original work is MIT; upstream notices are retained in LICENSE-APACHE and NOTICE.
