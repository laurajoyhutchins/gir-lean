# Correspondence with Mazor–Pass

Source: [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/), manuscript dated 25 November 2026, Counting from Geographic Information Retrieval: An Elementary Refutation of ETH.

The Lean project formalizes the mathematical construction with a common retrieval contract and a coefficientwise reconstruction theorem. Its final resource proof uses an explicit coupled schedule and a dense ownership representation; it need not reproduce every constant or numbered claim literally. The [manuscript](README.md) explains these choices, and the [formal correspondence](correspondence.md) lists the principal declarations in the frozen proof closure.

| Source paper | Manuscript correspondence |
| --- | --- |
| Sections 2–4: warm-up, geographic specification, and marked counting | Preliminaries, geographic retrieval, geographic counting; generic SchemeValid and coefficient reconstruction |
| Section 5, Definition 7 and Theorem 8 | Constant-weight robust retrieval, signed integer coefficients and rational parameter guarantees |
| Section 5.1 and Theorem 6 | Geographic block composition, placement, capacity, admission and complete scheduled scheme |
| Section 4.6 and Theorem 1 | Fixed-parameter combinatorial rate; actual coupled growing-parameter dimensions and uniform operational bound |
| Section 6, Lemma 10 and Corollary 11 | Occurrence copying, unused-variable multiplicity and exact reduced leaf |
| Appendix A, Lemma 13 | Disjoint counting sparsification, actual DFS terminal admission and visit bound |
| Corollary 12 | Frozen uniform exact-counting acceptance and decision consequence |

The final theorem was locally kernel-replayed on 11 December 2026. This closes the frozen project's own acceptance contract; it does not independently match every printed formula, the warm-up specialization, or Remark 9's quantitative schedule. No priority claim over the source construction is made. The final schedule is specified and bounded directly instead of relying on that remark.

For detailed historical equation and theorem-component links, consult the [pre-acceptance correspondence index](https://github.com/laurajoyhutchins/gir-lean/blob/45e34cd01f6c69f7e538338e8f59bb05f59e24f6/blueprint/mazor-pass.md). For independent review and reproduction of the final theorem, use [the reviewer guide](../docs/REVIEW.md).
