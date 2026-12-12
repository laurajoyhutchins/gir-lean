# Research and qualification roadmap

The mathematical target is the frozen acceptance theorem: exact model counting for arbitrary finite CNF, with a uniform subexponential operational bound on width-three inputs for the same fixed program. The frozen proof was locally kernel-replayed and the integrated source tree fully qualified and merged on 11 December 2026.

The [mathematical manuscript](../blueprint/README.md) now follows the complete dependency chain from signed retrieval through the final theorem. See the [reviewer guide](REVIEW.md) for the actual statement and evidence.

## Completed milestones

- Integrated the frozen acceptance contract, proof and compiler into main; retired legacy machine implementations and disconnected accounting modules.
- Completed the pinned standalone build, 449-module fresh replay, 7,963-declaration audit and 10,621 axiom reports.
- Qualified the 40 active blueprint declaration links and the manuscript build. All four workflows passed; see the [hosted receipt](verification/hosted-acceptance-qualification.md).

## Remaining work

1. Obtain independent complexity-theory review of the geographic argument, uniform resource bounds, exact specification, manuscript statement correspondence and finite-machine/encoding simulation.
2. Have independent reviewers reproduce the pinned integrated proof. Hosted CI qualification is already complete.
3. Optionally extract a concrete finite program and benchmark it. The theorem asserts classical existence and asymptotic worst-case cost, not practical running time.
4. Qualify the independent execution-injection certificate separately; it is not a premise of the canonical theorem.

The [historical research roadmap](https://github.com/laurajoyhutchins/gir-lean/blob/45e34cd01f6c69f7e538338e8f59bb05f59e24f6/docs/ROADMAP.md) documents the original proof milestones and their earlier integration status. They are not open premises of the frozen theorem.
