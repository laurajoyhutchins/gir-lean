# Canonical operational complexity completion ledger

Scope: #8, #244 and #258. The proof route is the actual typed executable and the generic PolyT compiler. The [historical ledger](complexity-completion-legacy.md) preserves earlier obligation IDs, evidence and implementation details for the #257 retirement audit. Those physical stack, port and serialized record obligations are no longer independent mathematical requirements. No original mathematical domain, exactness requirement, uniformity quantifier, resource bound or kernel gate is relaxed.

## Integration health

<!-- integration: BLOCKED -->

The concrete typed leaf compiler and its scheduled uniform numerical envelope are integrated. Combined-head qualification, concrete leaf run/resource composition, DFS and final acceptance remain outstanding. The candidate V1 contract in [FrozenContract.lean](../../research/contract/FrozenContract.lean) is unchanged. The public proof root rejects dependencies on hand-written GIR machine modules.

## Completion graph

Use ADMITTED only with exact-head full replay evidence and admitted prerequisites. CANDIDATE means implementation/proof present but not qualified at the combined boundary. OPEN means an implementation or mathematical obligation remains. BLOCKED means dependent on a missing prerequisite.

| ID | Acceptance boundary | Depends on | State | Evidence / next action |
| --- | --- | --- | --- | --- |
| F01 | Exact geographic count with signed ownership and occurrence multiplicity | — | CANDIDATE | Existing mathematical correctness results; combined head must qualify. Historical receipts retained separately. |
| F02 | Exact disjoint sparsification and uniform functional count on width-three CNF | F01 | CANDIDATE | uniformCount_exact; combined head must qualify. |
| U01 | Fixed computable schedule, terminal density and mathematical subexponential envelope | F02 | CANDIDATE | terminalPolynomial_uniform and scheduled dimension and visit bounds; combined qualification. |
| R01 | Actual typed occurrence reduction and scheduled preparation from terminal input | F01 | CANDIDATE | PolyTOccurrenceRun and PolyTPreparationRun.runs_uniform; no preloaded hints or tables. |
| P09 | Actual typed assignment, cluster and color contraction, exact result and compiler certificate | F01 | CANDIDATE | assignmentStep_poly, contractionCompiler, preparedCounterCompiler, runs_exact; v8 source replay. |
| U02 | Actual contraction and prepared-body resources; uniform scheduled numerical envelope | P09,U01 | CANDIDATE | `machine_runs_dimension_bound`, `preparedCounter_runs_physical_bound`, `scheduled_physical_dimensions` and `uniform_physical_dimensions` establish actual run bounds and the uniform numerical allowance on admitted preparation inputs. Combined qualification remains required. |
| L01 | Exact typed leaf with actual uniform step and reachable-state bounds | R01,P09,U01,U02 | BLOCKED | `concreteLeafCompiler` installs the actual prepared counter and `reduced_validGraph` establishes graph admission. Transport scheduled key invariants and the reduced model-count identity, apply the v9 polynomial run bound to the v10 numerical envelope, instantiate `DenseRunBound` and `runs_uniform`. |
| D01 | Actual normalized stepped DFS, parameter selection, branch selection, exact terminal admission and visits | F02,U01 | OPEN | Reuse the functional traversal, sharp visit theorem and generic typed compiler. Charge input parsing and normalization; no manually assigned stacks. |
| D02 | Full exact stepped counting computation with the real leaf callback and uniform time/state bounds | L01,D01 | BLOCKED | Compose the actual DFS and leaf; include all reachable states, input-size polynomial prefactors and signed/count accumulation. |
| A01 | Generic host/compiler and frozen Boolean-stack canonical answer interface | — | OPEN | Reuse uniform_host_result and exists_tm_result. Transport the finite working alphabet and framed output to V1. A generic compiler boundary, not separate GIR operation proofs. |
| U03 | One actual fixed compiled program, uniform time bound for all positive rational rates on width-three CNF and exactness for all finite CNF | D02,A01 | BLOCKED | Instantiate accepts_of_gir_runs, including exact wide branch; no rate-dependent machine, oracle or weakened contract. |
| A02 | Independent full exact-head kernel/axiom replay, specification review, evidence and paper alignment | U03 | BLOCKED | Full pinned qualification on the proposed merge head; allowed axioms only. |

## Definition of done

Every active row must be ADMITTED at its stated boundary and integration health must be CLEAR. The final result must bind one actual closed executable to the approved input/output encoding, full exactness domain and uniform time quantification. All execution bounds must refer to actual operational runs; no externally supplied cost function, precomputed batch or oracle. The independent final-head kernel qualification and contract review remain mandatory. Legacy deletion is not a prerequisite of the mathematical theorem, but must not remove live dependencies or evidence.

## Machine-readable checks

```sh
python3 scripts/proof_progress.py
python3 scripts/proof_progress.py --json
python3 scripts/proof_progress.py --gate
```

The checker requires all active obligation IDs and exact full-replay receipts for admitted/qualified rows, checks dependency closure and integration health, and fails the final gate while any active obligation is open. Use `--ledger docs/milestones/complexity-completion-legacy.md` to inspect the archived baseline with its original required IDs. Neither ledger is a substitute for independent theorem review.
