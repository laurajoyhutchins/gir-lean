# Final-theorem dependency inventory

Basis: #251 at `594afa76afe2e3577d544ebf983a7e1becaa3677`; #244 at `d1a11f4b7dc5cf921a37d995efb0cc2b6eddc3d3`. This is a source audit, not a qualification receipt. Preserve the existing completion ledger and acceptance contract; do not introduce a second proof hierarchy.

## Roots that actually exist

| Root | Scope | Does not establish |
| --- | --- | --- |
| `GIR.SAT.Sparsification.uniformCount_exact` | Exact typed width-three count with internally selected schedule | Physical runtime |
| `GIR.Complexity.Mathematical.UniformResourceEnvelope.uniform_polynomial_charged_count` | Aggregate subexponential polynomial charge on the actual completed traversal | That actual machine execution is dominated by this charge |
| `GIR.Complexity.PolyTScheduledConsumer.scheduled_consumer_execution` | One compiler fragment on the supplied scheduled typed input, with fixed polynomial time in the mathematical dimensions | Production of input from raw CNF, full host/DFS and external encoding |

The final acceptance root is not yet established. `research/contract/FrozenContract.lean` defines the candidate `GIR.Contract.V1.Accepts` predicate; do not count the predicate itself as a proof. The final machine, its fixed encoding, exactness on the specified domain, and uniform worst-case runtime must be bound together.

## Reuse rather than replicate

| Existing source | Reuse boundary |
| --- | --- |
| `GIR/Results/ExactSparsification.lean` | Exact leaf and actual visitation transport |
| `GIR/Complexity/Mathematical/Section46.lean` | Existing rate and structural preparation bounds |
| `GIR/Complexity/Mathematical/UniformResourceEnvelope.lean` | `terminalPolynomial_uniform` and `uniform_polynomial_charged_count`: use the fixed polynomial overhead rather than tighten constants |
| `GIR/Complexity/Mathematical/PolyTScheduledProducts.lean` | Scheduled inner and outer prefix size bounds |
| `GIR/Complexity/Representation/PolyTScheduledConsumer.lean` | `scheduledInput_len`, `scheduled_consume_exact`, `scheduled_consumer_execution` |
| `GIR/Complexity/Polynomial/PolyTDensePair.lean` | Reuse qualified dense pair update when its callers need it |
| `vendor/anthropic/GIRHostResult.lean` | Existing result-host construction; explicit external word encoding still required |

## Work backward from acceptance

Keep the existing obligation IDs, dependencies, receipts and status unchanged here. Their implementation-specific wording (especially P01, P03–P10) needs reconciliation when the replacement qualifies, not silent weakening. Preserve the old route while its consumers are live. The intended route is raw CNF preparation and parameter selection (R01/R02), typed production with bounded retrieval/assignment/product traversals (B01/P09/P10), typed consumption and multiplicity (C01–C03), a fixed leaf (L01), actual DFS and aggregation (D01/D02), then U02/U03/A01/A02. The polynomial-charge theorem is not an operational simulation.

Prioritize #251 and its #253/#254 children for actual typed generation, shared cursor folds and removal of private duplicates. #244 remains the combined qualification gate; #239/#246/#206 should supply reusable results or be retired only once their obligations and consumers are accounted for. Do not make a new controller merely to satisfy an old representation-specific ledger row.

## Reproducible declaration inventory

After building the exact imported modules on the pinned Lean toolchain, run:

```sh
lake env lean scripts/DeclarationClosure.lean > declaration-closure.tsv
```

The script traverses elaborated GIR declaration types and available values (including theorem proofs and opaque values), records constructor and recursor rule references, and emits external-reference edges without expanding external declarations. It reports separate roots, module ownership, internal declaration counts, external boundary counts and Lean's transitive axiom report. It intentionally does not identify unused declarations or assert proof equivalence: non-reachability from these provisional roots is not a deletion criterion. Imports, generated code/runtime attributes, reverse dependencies and external libraries need separate checks; the final root must be added when it exists. Use existing `scripts/check_dependencies.py --graph`, `scripts/proof_progress.py --json`, and the existing full kernel/axiom replay rather than a competing qualification system.

The tool is a candidate until exact pinned Lean replay succeeds. No counts or qualification status are asserted in this commit.

## Focused local regression (2026-12-10)

Restored the three library compiler archive parts and verified `PARTS.sha256`; Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The audit source matched Git blob `5d4aa0a7e88781ae3ebd0edf8b8e0d1fac96a206`. `python3 scripts/test_declaration_closure.py` passed locally (1 test, 3.768 seconds; test SHA256 `3cad78187872d5f2d0a597a357ee7f51f153be3c5842ba7d52f9875fd0498b4d`). The regression substitutes only the imports and roots of the actual audit, builds a synthetic imported GIR module and checks proof-only references, opaque values, constructors, recursors, deduplicated closure counts, axiom reports and rejection of a missing root. It is not a replay of the three project roots. The original focused run 48609654310 was cancelled; full milestone run 48609653592 was skipped. No actual GIR closure counts or qualification receipts are claimed. Run the real inventory after its imported modules qualify; no new CI workflow or manual full replay is introduced.
