# Canonical operational complexity completion ledger

Scope: #8, #244 and #258. The proof route is the actual typed executable and the generic PolyT compiler. The [historical ledger](complexity-completion-legacy.md) preserves earlier obligation IDs, evidence and implementation details for the #257 retirement audit. Those physical stack, port and serialized record obligations are no longer independent mathematical requirements. No original mathematical domain, exactness requirement, uniformity quantifier, resource bound or kernel gate is relaxed.

## Integration health

<!-- integration: CLEAR -->

The canonical typed counter, exact DFS composition, compiler and frozen acceptance theorem are integrated and fully hosted-qualified on 11 December 2026. The December 11 acceptance merge tree is identical to the qualified candidate; this is historical exact-tree evidence, not a claim that every subsequent revision has been replayed. See the [hosted receipt](../verification/hosted-acceptance-qualification.md). The current contract uses binary literal indices while preserving the original problem and machine model; historical receipts cover their original encoding. External mathematical review is not established by CI.

## Completion graph

Use ADMITTED only with exact-head full replay evidence and admitted prerequisites. CANDIDATE means implementation/proof present but not qualified at the combined boundary. OPEN means an implementation or mathematical obligation remains. BLOCKED means dependent on a missing prerequisite.

| ID | Acceptance boundary | Depends on | State | Evidence / next action |
| --- | --- | --- | --- | --- |
| F01 | Exact geographic count with signed ownership and occurrence multiplicity | — | ADMITTED | countWithScheme_eq_modelCount; occurrence_count_preserving; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| F02 | Exact disjoint sparsification and uniform functional count on width-three CNF | F01 | ADMITTED | uniformCount_exact; disjoint count composition; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| U01 | Fixed computable schedule, terminal density and mathematical subexponential envelope | F02 | ADMITTED | terminalPolynomial_uniform; structuralExponent_sublinear; uniform_physical_dimensions; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| R01 | Actual typed occurrence reduction and scheduled preparation from terminal input | F01 | ADMITTED | PolyTOccurrenceRun; PolyTPreparationRun.runs_uniform; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| P09 | Actual typed assignment, cluster and color contraction, exact result and compiler certificate | F01 | ADMITTED | assignmentStep_poly; contractionCompiler; preparedCounterCompiler; runs_exact; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| U02 | Actual contraction and prepared-body resources; uniform scheduled numerical envelope | P09,U01 | ADMITTED | machine_runs_dimension_bound; preparedCounter_runs_physical_bound; uniform_physical_dimensions; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| L01 | Exact typed leaf with actual uniform step and reachable-state bounds | R01,P09,U01,U02 | ADMITTED | PolyTLeafRun.concreteLeaf_runs_uniform; actual terminal admission; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| D01 | Actual normalized stepped DFS, parameter selection, branch selection, exact terminal admission and visits | F02,U01 | ADMITTED | PolyTDFSOrbit; Normalized.terminal_admission; actual DFS resource bounds; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| D02 | Full exact stepped counting computation with the real leaf callback and uniform time/state bounds | L01,D01 | ADMITTED | PolyTDFS.concreteCounter_runs_uniform; concreteCounter_raw_runs_uniform; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| A01 | Generic host/compiler and frozen Boolean-stack canonical answer interface | — | ADMITTED | PolyTFrozenLowering.exists_contract_lower; PolyTUniformHost.host_bound; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| U03 | One actual fixed compiled program, uniform time bound for all positive rational rates on width-three CNF and exactness for all finite CNF | D02,A01 | ADMITTED | PolyTFinalTheorem.theMachine_accepts; unchanged V1 contract; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |
| A02 | Independent full exact-head kernel/axiom replay, specification review, evidence and paper alignment | U03 | QUALIFIED | Hosted replay, axiom audit and declaration links complete; independent external statement/specification review remains outstanding; full=d7f042c3ad3b026b2d5ee2bd737771783e9af2db@48871607288. |

## Definition of done

All implementation/proof obligations are ADMITTED and integration health is CLEAR. A02 is QUALIFIED, not ADMITTED, because its combined boundary includes independent external mathematical review. The final ledger gate intentionally stays open until that review is established. Every active row must be ADMITTED at its stated boundary for the broader research-completion gate to pass. The final result must bind one actual closed executable to the approved input/output encoding, full exactness domain and uniform time quantification. All execution bounds must refer to actual operational runs; no externally supplied cost function, precomputed batch or oracle. The hosted exact-tree kernel qualification is complete; independent external contract and mathematical review remain mandatory for the broader research-completion gate. Legacy deletion is not a prerequisite of the mathematical theorem, but must not remove live dependencies or evidence.

## Machine-readable checks

```sh
python3 scripts/inspect_proof.py progress
python3 scripts/inspect_proof.py progress --json
python3 scripts/inspect_proof.py progress --gate
```

The checker requires all active obligation IDs and exact full-replay receipts for admitted/qualified rows, checks dependency closure and integration health, and fails the final gate while any active obligation is open. Use `--ledger docs/milestones/complexity-completion-legacy.md` to inspect the archived baseline with its original required IDs. Neither ledger is a substitute for independent theorem review.
