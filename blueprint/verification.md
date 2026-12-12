# Mathematical verification boundary

The manuscript describes the frozen final proof. Local replay and subsequent successful hosted qualification establish kernel acceptance for their respective source trees. They do not establish independent mathematical review of the specification.

The [reviewer guide](../docs/REVIEW.md) identifies the exact acceptance statement, proof artifact, replay and source map. A reviewer should in particular check:

| Boundary | Question |
| --- | --- |
| Robust retrieval | Are the signed coefficients and locality of the occupied restriction correct? |
| Geographic placement | Do swap locality, cyclic balance, allocation and advice budgets hold for the actual admitted graph? |
| Admission and advice | Does the total degree bound suffice for ownership? Are the full/split domains duplicate-free, complete and sound? |
| Marked contraction | Does the axis-independent reference polynomial give the same coefficients and satisfaction value? Is every marker counted once? |
| Ownership quotient | Does saturating earlier coordinates and truncating the current one preserve the coefficients assigned to that axis, including signed cancellation? |
| Sparsification and occurrence reduction | Do terminal scores sum to the raw count, including empty cases and declared unused variables? Is the reduced size bounded in the original ambient dimension? |
| Uniform physical dimensions | Is each materialized list, cursor, cluster assignment domain and dense cell allocation charged at the actual growing parameters? |
| Operational cost | Is the encoded state measure related to finite words? Are all reachable states bounded and the actual initialization, step and output certified? |
| Acceptance | Is the frozen contract unchanged, the same finite machine chosen before the rate, and the exact output required on all finite CNF? |
| External consequence | Is the finite-stack simulation and ordinary explicit input-encoding conversion polynomial with a fixed exponent? |

## Finite checks

Run:

~~~sh
python3 blueprint/checks/audit_identities.py
~~~

The exact-integer checker compares full-assignment marked references with cluster contraction on small two-slot instances and compares closed-form retrieval coefficients with alternating sums for constant-weight pairs of half-width 1 through 5. These fixtures exercise negative coefficients, coincident cluster labels and ownership beyond the first axis. They are not universal proofs or a test of the entire final counter.

## Qualification

The [historical verification checklist](https://github.com/laurajoyhutchins/gir-lean/blob/45e34cd01f6c69f7e538338e8f59bb05f59e24f6/blueprint/verification.md) records the pre-acceptance audit. For current claims, independently replay the frozen closure and compare the exact statements, axioms and dependency identities. Public source integration and hosted fresh replay are complete, including 40 active declaration links; see the [hosted receipt](../docs/verification/hosted-acceptance-qualification.md). External reproduction, mathematical review, extraction and empirical performance remain separately tracked.
