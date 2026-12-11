# Research and qualification roadmap

The mathematical target is the frozen acceptance theorem: exact model counting for arbitrary finite CNF, with a uniform subexponential operational bound on width-three inputs for the same fixed program. The frozen proof was locally kernel-replayed on 11 December 2026.

The [mathematical manuscript](../blueprint/README.md) now follows the complete dependency chain from signed retrieval through the final theorem. See the [reviewer guide](REVIEW.md) for the actual statement and evidence.

## Remaining qualification

1. Integrate the exact frozen source closure and immutable source manifest into the public repository without altering the frozen specification.
2. Rebuild and independently replay the integrated revision with pinned Lean/Mathlib. Check the final declaration and named program's axiom reports and dependency identities.
3. Match active blueprint declaration links to the integrated root; compile the PDF/HTML and check the statement correspondence.
4. Obtain independent complexity-theory review of the geographic argument, uniform resource bounds and finite-machine/encoding correspondence.
5. Separately extract a concrete finite program if desired and benchmark. The theorem is about classical existence and asymptotic worst-case cost, not practical running time.

The [historical research roadmap](https://github.com/laurajoyhutchins/gir-lean/blob/45e34cd01f6c69f7e538338e8f59bb05f59e24f6/docs/ROADMAP.md) documents the original proof milestones and their earlier integration status. They are not open premises of the frozen theorem.
