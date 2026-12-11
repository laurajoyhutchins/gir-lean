# Operational complexity completion ledger

Scope: [milestone #8](https://github.com/laurajoyhutchins/gir-lean/pull/8), not a claim that ETH has been disproved.
Snapshot: 2026-12-08; admitted milestone head `42f33a67f82faaab2e669ef26635914a49a54d75`.
This is the coordination source of truth for open proof obligations; the Lean
blueprint remains the source for mathematical statements and dependencies.
The existing [acceptance gate](bit-complexity.md) is normative. The
[review contract](../../research/contract/FrozenContract.lean) is a candidate
specification, not automatically a frozen or proved theorem.

## Canonical proof route (PolyT cutover)

The active proof on #258 uses the actual typed preparation, dense contraction and leaf computation with the generic PolyT host compiler. The historical hand-written machine milestones below record earlier implementation and qualification evidence; their physical stack, port, record, stream and serialization obligations are **not prerequisites** of the canonical proof. No corresponding mathematical exactness or resource obligation is waived. In particular P01–P08, serialized batch emission P10, C01–C03's preloaded interfaces, and fixed physical register placement are superseded as implementation requirements, not evidence that the replacement is qualified. The original rows remain available for #257's deletion audit; their statuses must not be interpreted as the progress of the typed route.

| Active obligation | Concrete boundary | Status |
| --- | --- | --- |
| Exact functional count | `uniformCount_exact` | Existing mathematical result |
| Actual typed preparation and contraction | `PolyTPreparationRun.runs_uniform`, `assignmentStep_poly`, `preparedCounterCompiler`, `PolyTContractionRun.runs_exact` | Candidate; packet replay, combined qualification required |
| Actual contraction resources | Uniform bound on each cluster/color traversal and intermediate table/state | Open |
| Dense body and leaf resources | `ContractRuns`, `DenseRunBound`, `PolyTLeafRun.runs_uniform` | Conditional composition; instantiate actual machine |
| Normalized exact DFS | Actual stepped counter from the raw typed CNF | Open composition |
| Generic compiler and interface | `uniform_host_result`, Boolean alphabet and canonical answer transport to frozen V1 | Generic compiler theorem present; final interface transport open |
| Final acceptance | `Accepts theMachine` on the unchanged contract | Open |

## Integration health

<!-- integration: BLOCKED -->
Current #8 combined replay failed (focused 48130859385, full 48130859451):
the tested merge commit faace867dc1021fe2228bb581d3efee0272f6d58
against main 51353b2930891c23ed1ef19054af0633a67ec2c6 lacks
GIR.Counting.Algorithm imported by GIR.Complexity.ContractionBounds.
#134 owns the combined architecture reconciliation. Its earlier head ea553905dd6a4797c0fa49a1e570a97f41840c71 passed full 48124672090 and focused 48124672216 against the previous milestone; #118 must now be reconciled. Coordination recorded in #134 comment 7527304532. Do not create a duplicate rename branch. This is not a failure of the isolated #118 proof. Clear
the blocker only on a passing full combined replay of the repaired
milestone. The integration marker is a separate completion gate.

## How to read and maintain this ledger

Each ID is a stable acceptance obligation, not a module or pull request.
Dependencies indicate what must be established to close a row, not what
prevents independent implementation. A row is done only at its stated
boundary. Never infer a producer from a consumer, or a machine bound from
a structural receipt.

States:

- **ADMITTED**: exact result integrated into #8, with recorded qualification;
  a subsequent incompatible change reopens the affected row.
- **QUALIFIED**: candidate passed full pinned kernel and axiom replay but
  is not yet admitted to the current milestone.
- **FOCUSED**: focused replay passed; full integration is still required.
- **CANDIDATE**: implementation or proof exists, but current exact-head
  qualification is missing or failing.
- **OPEN**: the required executable definition or theorem is missing.
- **BLOCKED**: closure depends on an unresolved upstream obligation. Work
  on independent portions is allowed.

Do not count CANDIDATE, FOCUSED, or even unmerged QUALIFIED rows as completed.
For ADMITTED, record exact source revision, declaration, acceptance boundary,
and passing full replay; preserve evidence when merging. Update this ledger
in the same integration PR that changes a row. When a worker hands off a
packet, name its ID and precise remaining failure. A PR is an implementation
vehicle, not a new obligation by itself.

## Completion graph

The dependency relation below is deliberately coarse enough to remain stable
when implementation files are reorganized. It includes both sides of the
leaf boundary and the uniformity/DFS composition; a percentage of modules
or number of PRs is not progress toward the final theorem.

| ID | Acceptance boundary | Depends on | State | Evidence / next action |
| --- | --- | --- | --- | --- |
| F01 | Exact scheduled geographic functional count and occurrence reduction, with signed ownership and unused variables | — | ADMITTED | GIR.Reduction.scheduledOccurrenceRun_exact and scheduledOccurrenceRun_complete; GIR.Counting.scheduledRun_exact. This row is functional only. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| F02 | Disjoint functional sparsification and exact count composition | F01 | ADMITTED | GIR.Sparsification.scheduledSparseRun_complete; functional result, not a finite machine. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| C01 | Actual contraction stream consumption, signed accumulation, canonical count output, prefix-space bound | F01 | ADMITTED | ScheduledCountOutput.execution; #121 full run 48084008034, merged at a22509d72165f1574d1af584616069a3b4a855ae. Initial stream is preloaded. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| C02 | Actual unused-variable header cancellation and canonical count shift | F01 | ADMITTED | #125, full 48084822580; integrated via #133, full 48090670407. Header and marker inputs are preloaded. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| C03 | One actual preloaded occurrence leaf composes C01 and C02, exact count and measured trace | C01,C02 | QUALIFIED | PreloadedOccurrenceLeaf.execution, #130 full 48090438841; staged #136. full=197653346c92e128530954a82eb8ca87e27e8b84@48090438841 |
| B01 | Structural geographic construction receipts project to actual batches, with visit bounds | F01 | ADMITTED | PreparedBatchProduction.scheduledBatchReceipts_value and scheduledBatchReceipts_charge; #118 full 48125109045, merged at 42f33a67f82faaab2e669ef26635914a49a54d75. Does not charge complete physical bit operations. full=88ff360270af8eabd1947e420d09dcd514a717de@48125109045 |
| P01 | Canonical key equality and record framing on actual finite ports | — | ADMITTED | #117 qualified producer primitives; InsertionKeyMachine.compareKey_eval, ProducerFrameMachine.termHeader_eval. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| P02 | Actual signed coefficient product/addition, canonical magnitude and sign, explicit bit cost | — | QUALIFIED | #132 28ef0a396766b7970801e3ce411b9f18f35b19fb full 48092648862; staged #136. full=28ef0a396766b7970801e3ce411b9f18f35b19fb@48092648862 |
| P03 | Actual record inspection and hit/miss dispatch, preserves query/source and scratch invariant | P01 | CANDIDATE | #137 focused 48126220688 failed only on iterator payload-length arithmetic; repaired; synchronized at 13fb2ccf4c7a3ffc76626b37363356e595a60192. Replay required. |
| P04 | Fixed iterator stops at first matching key and returns exact inspected reversed prefix, matching coefficient and unread suffix | P03 | CANDIDATE | #137 InsertionRecordIterator.exact_execution candidate identifies reversed inspected prefix, retained coefficient and exact unread source (consumed terminator on exhaustion). Combined replay 48134075237/48134075238 pending. |
| P05 | Actual canonical coefficient routing from match/exhausted search | P02,P04 | CANDIDATE | #139 48b4caec7385a40208d8036e79c10d4b0c218262, focused 48126738574 failed; parser naming and positivity repaired; subsequent alias and squared budget normalization repaired at 816c5fd4264df28ab8183a8381771ba3b787f1ae; port adapter only, not yet integrated into search. |
| P06 | Actual replacement payload creation and cancellation/splice on shared ports, including suffix orientation and scratch cleanup | P01,P05 | OPEN | #135 terminal splice fully qualified 48125242095 on dd516836c2c01e0b1f0b87fbd1b0cbea79ed4330. Requires measured transfer/reframing and correct exhausted suffix. |
| P07 | One fixed measured insertTerm command on serialized input/output; exact equality to native insertTerm including first-match semantics, zero, duplicate keys and no-match | P04,P05,P06 | BLOCKED | Compose existing commands without a free serializer, semantic branch decision, or hidden reset. |
| P08 | Measured coordinate-vector addition and coefficient pair product; nested polynomial fold uses P07, with support/mass/width and per-operation bounds | P02,P07 | OPEN | Need actual coordinate record traversal, arithmetic, truncation and nested fold, not scanMul equality alone. |
| P09 | Measured local factor/cluster polynomial generation and contraction, including actual retrieval checks and sums | B01,P08 | OPEN | Reuse structural receipts; qualify actual finite-machine loops for decoder, factors, assignment visits and cluster products. |
| P10 | Measured batch/advice/mask/axis/cluster traversal and emitted record stream, exactly equals scheduledBatches encoding | B01,P09 | OPEN | Must charge advice and mask enumeration, counters, indexes, storage and framing; no preloaded contraction stream. |
| R01 | Actual raw-input parsing and occurrence-copy preparation, used markers, declared n, and graph data on machine ports | F01 | OPEN | Source reduction functional theorem is not an executable preparation bound. Handle empty clauses and unused variables. |
| R02 | Actual coupled parameter selection and geographic placement/advice construction on runtime words, with bit costs | R01,B01 | OPEN | Charge parameter setup, placement scans, all allocations, advice setup and encoding; no external parameter or prepared-view oracle. |
| L01 | One fixed leaf program from raw admitted terminal CNF to exact canonical original count, measured time and all-prefix space | C03,P10,R01,R02 | BLOCKED | Compose actual raw preparation, production, consumption and multiplicity; input cannot include precomputed batches or headers. |
| U01 | Fixed computable schedule, actual terminal density, uniform batch enumeration exponent | F02 | ADMITTED | UniformTerminalDensity.uniform_terminal_batch_rate; #133 full 48090670407. Conditional on terminal admission, not whole-leaf complexity. full=f039648406850b1e2e4c6a33deeafb416090e445@48123534569 |
| U02 | Uniform bound on all actual leaf costs, including preparation, assignment/cluster enumeration, support, bit widths, indexing, emitted stream, memory and multiplicity | L01,U01 | BLOCKED | Use existing UniformGrowth and coupled schedule; charge all exponential factors, constants and polynomial degrees. No per-batch cost left as premise. |
| D01 | Actual normalized DFS traversal, terminal admission, measured branch selection and visitation count/size with fixed runtime threshold | F02,U01 | CANDIDATE | #141 scheduled DFS visit bridge and density adapter, head 42c2086fb298ed877653d8a66fbdff14111c88bf; normalized frame production and actual leaf contract still open. Reuse vendored DFS and native VisitTransfer/Totality infrastructure. |
| D02 | Actual leaf installed into DFS callback, measured global count aggregation, exact output and prefix-space, without unproved LeafContract | L01,D01 | BLOCKED | Refine actual DFS leaf contract using L01; include frame cleanup and all visits, terminal multiplicity and count addition. |
| U03 | Uniform subexponential total runtime of the same fixed closed DFS machine on all valid width-three CNF | U02,D02 | BLOCKED | Compose sparsification and leaf growth, input-size polynomial factors; forall positive rational rates with constants independent of formula. |
| A01 | Final finite-alphabet operational acceptance theorem on the approved machine, encoding and domain, with exactness, totality and uniform bound | U03 | BLOCKED | Audit the approved contract against actual statement; candidate V1 additionally requires exactness on arbitrary finite CNF and Mathlib FinTM2 semantics. If retained, prove required machine refinement and broader exactness; do not mark it done on a width-three-only theorem. |
| A02 | Independent full replay of the final theorem and every transitive dependency on the proposed merge head, allowed axioms only, evidence and paper/blueprint alignment | A01 | BLOCKED | Exact revision, pinned dependencies, clean kernel and regression replay, declaration statements, no external oracle or weakened contract. |

## Next work, ordered by dependency leverage

1. **Qualify and admit existing packets:** #118 (B01) is admitted; #136 (C03/P02) full replay was cancelled, retry combined qualification;
   #135 (part of P06). Resolve #137 inspection/dispatch/iterator failures
   before further feature growth, and qualify #139 independently.
2. **Close P07**, not merely another adapter. One real serialized insertion
   execution is the acceptance unit. Explicitly prove the exact reversed
   prefix/unread suffix semantics from the ordered Visits result.
3. **Close P08–P10** in order. Reuse the existing qualified structural
   envelopes and producer primitives. A measured nested product is the
   next acceptance unit after insertion.
4. **Independent parallel lanes:** R01/R02 (raw preparation and geographic
   construction), D01 (actual normalized DFS), U02 algebraic envelope
   components. These lanes must name interfaces and not duplicate P07.
5. **Close L01, U02, D02, U03, A01, A02.** Until then, #8 is open.

## Definition of done

All required rows must be ADMITTED at their stated boundary. The final
review must show an actual fixed executable beginning with the approved
raw input encoding and ending with the canonical exact count. The theorem
must quantify over the entire approved input domain and all positive
rational rates, not just an example, a fixed rate, a preloaded input or a
family of rate-specific machines. Every cost must be connected to measured
operational semantics and justified uniformly. The exact accepted
statement and axioms must be independently inspected; full pinned
qualification on the exact merge head must pass. The manuscript and
blueprint must describe precisely the result proved.

A green CI check on a partial lemma does not mean the theorem is finished.
If contract review changes the target, record the decision separately
and update this ledger explicitly; never silently narrow the domain,
change encodings, relax cost semantics, or omit a required dependency.

## Machine-readable checks

The table above is the only status source. Run:

```sh
python3 scripts/proof_progress.py
python3 scripts/proof_progress.py --json
python3 scripts/proof_progress.py --gate
```

The default command validates the required baseline IDs (so deleting an open row cannot satisfy the gate), dependencies, cycles, admitted dependency closure, and structured full-replay receipts, then reports admission-ready and implementation-ready work and all blockers. The separate gate exits nonzero until all rows are admitted and integration health is CLEAR. Full evidence receipts have form `full=<40-character commit>@<GitHub run id>`. For an optional live check with authenticated GitHub CLI and complete git history, use `--verify-evidence`: verifies successful kernel run metadata at the recorded PR head, and ancestor membership for admitted rows. A pull-request workflow can test a synthetic merge commit, so this check does not by itself prove that the tested tree equals the recorded head tree. The actual checked-out revision must be independently inspected for final admission. This verifies receipt identity, not the truth or adequacy of the mathematical statement. Status changes still require review of the stated theorem boundary. The ordinary CI check intentionally does not require the open milestone to be complete.
