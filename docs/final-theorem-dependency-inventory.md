# Final-theorem dependency inventory

> Historical dependency inventory; source locations and status below refer to the recorded revisions, not current main. See the [current reviewer guide](REVIEW.md) and [historical evidence index](verification/historical/README.md).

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
python3 scripts/inspect_proof.py closure > declaration-closure.tsv
```

The script traverses elaborated GIR declaration types and available values (including theorem proofs and opaque values), records constructor and recursor rule references, and emits external-reference edges without expanding external declarations. It reports separate roots, module ownership, internal declaration counts, external boundary counts and Lean's transitive axiom report. It intentionally does not identify unused declarations or assert proof equivalence: non-reachability from these provisional roots is not a deletion criterion. Imports, generated code/runtime attributes, reverse dependencies and external libraries need separate checks; the final root must be added when it exists. Use existing `python3 scripts/inspect_proof.py dependencies`, `python3 scripts/inspect_proof.py progress --json`, and the existing full kernel/axiom replay rather than a competing qualification system.

The tool is a candidate until exact pinned Lean replay succeeds. No counts or qualification status are asserted in this commit.

## Focused local regression (2026-12-10)

Restored the three library compiler archive parts and verified `PARTS.sha256`; Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The audit source matched Git blob `5d4aa0a7e88781ae3ebd0edf8b8e0d1fac96a206`. `python3 scripts/test_declaration_closure.py` passed locally (1 test, 3.768 seconds; test SHA256 `3cad78187872d5f2d0a597a357ee7f51f153be3c5842ba7d52f9875fd0498b4d`). The regression substitutes only the imports and roots of the actual audit, builds a synthetic imported GIR module and checks proof-only references, opaque values, constructors, recursors, deduplicated closure counts, axiom reports and rejection of a missing root. It is not a replay of the three project roots. The original focused run 48609654310 was cancelled; full milestone run 48609653592 was skipped. No actual GIR closure counts or qualification receipts are claimed. Run the real inventory after its imported modules qualify; no new CI workflow or manual full replay is introduced.

## Pinned source import audit (2026-12-10)

Source revision: `5b5bd1d82e6871c754e7a1d487bf68d6819fe1ea` (this PR before this documentation update).
Recursive Git tree was untruncated. There were 486 GIR modules below GIR/.
The union of local import closures of the three root modules was fetched
completely (177 modules, zero failed blob requests), with import syntax
matched as in scripts/check_dependencies.py. These counts include the root
module, exclude external modules and are not elaborated declaration counts.

| Root module | Local modules | GIR.Complexity.Machine modules |
| --- | ---: | ---: |
| Composition.UniformCount | 132 | 0 |
| Mathematical.UniformResourceEnvelope | 169 | 4 |
| Representation.PolyTScheduledConsumer | 95 | 0 |
| Intersection of all three | 88 | 0 |
| Union | 177 | 4 |

309 GIR modules lie outside this provisional module union. That is not an
unused-declaration count, nor authorization for deletion. The missing
end-to-end producer/host and acceptance roots can enlarge the union.

### Concrete extraction targets

1. **Visit arithmetic independent of the DFS implementation.**
   Mathematical/UniformCount imports Machine/ScheduledDFS for the
   uniform_visit_envelope result; Mathematical/UniformResourceEnvelope
   also uses that result. ScheduledDFS contains four pure bound lemmas:
   visitExponent_sublinear, rounded_visit_bound, visitPrefactor_polynomial,
   uniform_visit_envelope. Their prerequisites include
   scheduled_sparse_rate_sublinear (Asymptotics/UniformGrowth),
   scheduleThreshold_quadratic (Composition/UniformTerminalDensity) and
   depthConstant_three (Composition/VendoredOperationalContracts).
   Extract the last arithmetic fact to a mathematical owner using the
   original SparseCharging definition, then move the four bound lemmas
   together. Preserve declaration names and proof bodies if possible; no
   alias or second proof. Leave execution declarations in ScheduledDFS.
   Remove the import of Machine/ScheduledDFS from mathematical consumers
   only after exact focused replay, and audit reverse dependencies.
   This is a candidate route to severing ScheduledDFS, RawInputLoader
   and RegisterDFSCore from the mathematical envelope's local import
   closure. Do not claim that its current legacy execution callers
   have been replaced.

2. **Separate the rate from the serialized consumer allowance.**
   Mathematical/UniformCount.consumerAllowance uses
   ScheduledStreamInput.inputBound and timeBound. Its
   geographicCharge_uniform invokes CoarseStreamEnvelope.uniform_preloaded_rate.
   CoarseStreamEnvelope also owns representation-independent results
   (fixed_power_sublinear, numeric_dimensions_le, upperExponent_le_succ)
   used by ProducerResources and UniformResourceEnvelope. Move these
   generic facts to their appropriate mathematical owners without
   re-proving them; preserve existing legacy rate theorems for their
   live callers. The typed route already has scheduledInput_len and
   scheduled_consumer_execution and does not import a GIR machine module.
   Connect its actual generation and consumption to the mathematical
   support/mass/visit envelope before retiring the serialized route.

3. **Keep the existing uniform composition.**
   ProducerResources.uniform_producerDimension already gives one
   sublinear exponent and a fixed polynomial bound; the aggregate
   uniform_polynomial_charged_count already absorbs arbitrary fixed
   polynomial overhead. Reuse these theorems, rather than proving a
   new asymptotic bound per compiler operation. A charge domination
   theorem for the actual raw-input computation is still required.

The other active worker heads were unchanged by this audit. At inspection,
#256 focused run 48634972063 was in progress, #251 and #244 latest focused
runs had been cancelled, and #253's focused run had failed. Thus no
project-wide elaborated declaration inventory or fresh qualification is
asserted. No Lean source was changed for these extraction suggestions.

## Acceptance hierarchy and integration ownership (2026-12-10)

This records the reviewed order of work, not a new acceptance specification.
The original milestone #12 and the stronger provisional
`GIR.Contract.V1.Accepts` are distinct; neither is edited or declared
satisfied here. The candidate contract remains subject to explicit review.

### First target: the existing #12 mathematical milestone

Prove one fixed finite-alphabet machine that computes the exact model
count on every encoded finite width-at-most-three CNF, including empty
clauses, repeated literals/clauses, and unused declared variables. Its
input and output encodings must be fixed, with a proved semantic link
to the raw-CNF count; the same executable must satisfy both correctness
and worst-case time. For every positive rational p/q there must exist
constants C,d independent of the input, with time bounded by
C*(L+1)^d*2^ceil(p*n/q), where n is the original declared variable
count and L the actual encoded input length. The machine must be
selected before p,q and the input. No external fuel, supplied
preparation, reference count oracle, or hidden parameter-dependent
program is allowed. The resulting exact count implies a decision
procedure after a charged zero test and the standard model-count
positivity equivalence.

Use the already available `Stepped.Runs` and `IsPolyT` interfaces and
`Groundwork.exists_tm_result`, rather than a new compiler. Supply
actual T and S bounds on all runs (including initialization,
intermediate state, termination and output), then absorb the fixed
host overhead c*(T+1)*(L+S+1)^c. Use the existing
`ScheduledExecutionEnvelope.executionPolynomial_uniform` /
`ScheduledControllerResources.reservePolynomial_uniform` for the
cluster assignment reserve; do not silently substitute the smaller
terminal charge. Reuse `sublinearEnvelope_rational` for the conversion
to all rational rates. The internal schedule is already selected from
the original n, so a second budgeted-restart uniformizer is not part of
this path. The older restart notes in research/contract/UNIFORMIZATION.md
are historical proposals, not implementation requirements for #12.

### Subsequent refinement targets, if retained

| Additional requirement | Required evidence |
| --- | --- |
| All work alphabets Boolean | Fixed-block alphabet simulation and endpoint correspondence to the restricted FinTM2 Program, with fixed overhead. Existing StackAdapter terminal proof covers a single Boolean and targets a primitive tape machine, not arbitrary-length count output. |
| Unframed canonical binary Nat output | Certified output conversion from the host result word, including orientation, framing removal, zero representation and cleanup. |
| Exactness on arbitrary-width CNF | A deterministic parsimonious reduction with unique auxiliary extensions, actual preprocessing execution and identity on width-three inputs, or another qualified exact method. No general-width subexponential claim in the original n. |

These are separate refinements of the same mathematical objective,
not alternative backends. Keep the stronger provisional predicate
unchanged; do not claim it follows from the first target alone.
If the final reviewed contract retains the extra requirements, it
remains open until they are established. A finite-alphabet theorem
does not certify a Boolean-stack machine by definition.

### Session boundaries

#258 owns canonical dense PolyT execution and resource composition
(current observed head c37ec4069d6ef4b97e9ff4c75cea0a4ca3e3cbcb).
#12 owns the final theorem and acceptance; #244 owns full qualification.
#251/#253/#254 own their existing typed production/traversal work;
#257 owns legacy deletion experiments. #256 is read-only theorem
dependency and complexity review. #259/#260 are limited source
relocations; their static source checks do not qualify a new machine.
Do not introduce a competing producer, scheduler, compiler or deletion
branch. Review the evolving canonical head before recommending any
further changes.

The primary source review was performed against #258 at
ec59db13a6b82dbd7a181552ff0e88eb1c20e830 and #12 at
e5970dfdc51f2f3c5eab00447aa04cbdae2a0802. See the review comments
[#12](https://github.com/laurajoyhutchins/gir-lean/pull/12#issuecomment-7599376001)
and [#258](https://github.com/laurajoyhutchins/gir-lean/pull/258#issuecomment-7599376354).
No Lean declarations, milestone acceptance gates, ledger statuses,
or qualification receipts are changed by this documentation.

## Qualification and integration follow-up (2026-12-10)

The earlier source import counts are pinned historical observations, not
a claim that the current canonical dense path has the same closure.
The two mathematical extraction PRs preserve all 17 relocated declaration
bodies and names. Their combined source closure removes local imports of
GIR.Complexity.Machine from the three historical audit roots. This does
not establish semantic independence from the serialized numerical model
or an actual compiled declaration closure.

- #259 original head a0c4e47f: focused run 48636969434 built
  ScheduledVisitBounds, VendoredOperationalContracts and ScheduledDFS.
  All six relocated theorem axiom reports contain only propext,
  Classical.choice and/or Quot.sound. The broader run failed in
  PreparedBatchProduction.lean:113 (unchanged parent blob 1736e82c);
  the full log axiom checker did not execute.
- #260 original head ba6101fa: focused run 48637864180 succeeded;
  662 transitive axiom reports checked. That run does not cover all
  #259 targets or qualify a new machine.
- Both were synchronized with #251 at 9ec6797f, including the existing
  PreparedBatchProduction repair and typed consumer fixes.
  New heads e0283d26 (#259) and 1933f54b (#260) have automatic focused
  runs 48643814713 and 48643823332, in progress at observation.
- At #244 4f83602a, five pre-extraction source files match exactly;
  two new asymptotics modules can be adopted by blob. Preserve
  canonical changes in GIR.lean and ScheduledBatchVolume.lean by
  adding just the imports and relocated allowance definitions.
  See [integration handoff](https://github.com/laurajoyhutchins/gir-lean/pull/244#issuecomment-7599996442).
- #258 4bc32aa2: dense readout length proof and dense pair elaboration
  errors block the current convolution build. See
  [decoded CI diagnostics](https://github.com/laurajoyhutchins/gir-lean/pull/258#issuecomment-7599894792).
  These are not proof of correctness or incorrectness of the overall
  GIR complexity claim.
- #262 passed both focused and full qualification and was merged into
  main by its own integration session. Its qualification does not
  transfer to other heads.

The exact-head declaration inventory still needs execution against
the actual compiled roots. No usable build artifact was returned by
the inspected workflow artifact listings. The isolated Lean regression
is not a substitute. Keep the audit read-only and do not promote
milestone ledger status. This synchronization imports only the two
existing #251 repair files and updates this document; no independently
modified mathematical declarations.


## Canonical integration update (2026-12-11)

The preceding measurements are historical and pinned to their original source revisions. On canonical #258 at `a8dd0ca6925d030ef93426453ac872c50d05c9df`, the audit also selects the actual `PolyTPreparationRun.runs`, `PolyTContractionRun.runs_exact`, `PolyTLeafRun.runs_exact`, and `PolyTUniformHost.uniform_host_result` roots. These expose preparation, contraction, leaf and host obligations separately. The earlier serialized and typed-batch roots remain useful for identifying overlap while the cutover is incomplete. The extracted scheduled dimension and visit arithmetic is now present; the old dependency counts must not be used as deletion criteria. `research/contract/FinalAcceptance.lean` and `ContractGIRBridge.lean` contain conditional acceptance compositions, not an unconditional `Accepts` proof. Their module ownership lies outside GIR, so this GIR-only inventory does not claim to enumerate their declaration closures. Run the updated inventory only after the selected imports have built; no new closure counts or qualification status are asserted.
