# Lean verification

An independent Lake package and transitional Python host for incremental,
receipt-backed Lean qualification. The host has no third-party Python dependencies. The current backend targets
Lean 4.36's compiled module format and standard Lake package layouts.

Install locally: `python -m pip install ./packages/lean-verification`.
A project supplies a tracked `lean-verification.json` describing its libraries
and Lake build targets, alongside its toolchain pin and Lake lockfile.

```json
{"libraries":[{"source_dir":".","globs":["Example.lean","Example/**/*.lean"]}],"targets":["Example"]}
```

`lean-verify --root /path/to/project incremental --report .lake/report.json`
checks all registered sources, exact external dependencies, and transitive axioms.
`full` adds Lake package acceptance and disables evidence reuse.

The engine binds its own sources and the target project's inputs to evidence.
Project-specific acceptance procedures can use the Python adapter interface.
The Lean planner certifies dependency ordering and minimum missing-key coverage
conditional on sound evidence and checkers. This does not formalize the host,
filesystem, Lake or hashing implementation. Evidence banks must be trusted.

GIR-specific policy, hosted authorization, and complexity extraction live
outside this package. The live watcher remains part of the GIR integration
for now. Unsupported Lake configurations and nonstandard axioms fail closed.

## Native migration

Build the native qualification core (Lean 4.36.0):

```sh
cd packages/lean-verification
lake build
printf '%s\n' '{"required":["A","B"],"receipts":["A"]}' | .lake/build/bin/lean-verification-plan
```

The same Lean source serves the native executable and the current host's
interpreted planner. The native protocol also accepts `topological`,
`invalidate`, and `receipt` operations. Graph ordering is checked, and
invalidation has kernel-checked preservation and edge-propagation lemmas.
The typed receipt checker handles metadata only; actual file digests remain
an IO obligation. CI compares these operations with the Python reference.
The Python host still owns input capture, hashing, Lake/process orchestration,
artifact storage, scheduler and live watch. Do not use the native planner as
an independent end-to-end qualifier until those layers are migrated.

### Native evidence IO

The native executable now supports hash, lookup, publish and restore. It
reads the same receipt schema as the reference host, rejects symlinks and
unexpected inventory, hashes payloads with GNU sha256sum, streams binary
copies, and stages publication in the bank before rename. The system utility
and filesystem are explicit trust boundaries; no cryptographic proof is
claimed. Bank roots and restore directories must be trusted, private, and
free of concurrent writers. Interrupted replacement fails closed, not as
a successful new entry. Retention and external preparation remain host IO.
Set LEAN_VERIFICATION_NATIVE to the absolute path of a qualified executable
to exercise native evidence IO and planning through the transitional host.
The executable digest is included in the captured verification context.
The generic end-to-end fixture now exercises this backend in CI; the
reference tests continue to exercise Python. Native execution is opt-in
until performance and full integration are qualified.

### Native scheduler and kernel execution

The opt-in native backend now executes the entire local module DAG in one
call. It uses bounded Lean IO tasks, longest downstream path priority,
and waits for verified prerequisites before dispatch. Fresh jobs run the
actual Lean compiler in the isolated search environment; reuse jobs restore
and rehash exact evidence. A failed job drains outstanding tasks and prevents
new dispatch. The completed trace is checked again before returning to the
host. The host continues to own source capture, external preparation, auxiliary
obligations, and transaction publication. The scheduler's eligibility predicate
is proved correct; the complete asynchronous runtime is not formally verified.

### Native manifest observation and import parsing

With the native backend selected, Git tracked/untracked observations,
filesystem inventory, ordinary-file/canonical-path validation, and batched
SHA-256 input hashing run in Lean. The native header parser receives the
exact manifest-checked source text, uses Lean's own import grammar, and
rejects syntax errors. All import modes are retained as dependencies.
Project-specific scope selection and final manifest assembly remain in the
transitional host; the final re-observation is still mandatory. The native
executable and engine source identity are still bound to evidence.

### Native external dependency operations

Pinned Git package observations, Lake root preparation and compiled import
header reads now use Lean IO in the native path. The compiled reader uses
Lean's resolver against the explicit pinned search order. Changed artifact
bytes are hashed in batches; the existing host retains its precise stat
memo, receipt envelope, and portable dependency key encoding. Native and
interpreted header facts have separate driver identities, so old facts
cannot authorize a different reader. Whole-environment fallback remains
mandatory if precise compiled closure inspection fails. Native external
identity construction is not yet a complete replacement for the host.

The native closure-identity fold now computes the same SHA-256 keys as the
host for the restricted canonical ASCII JSON domain of module names, package
names and digest records. It requires a complete acyclic external graph,
explicit core dependencies and root coverage. Unsupported encodings fail
closed to the whole-environment fallback. The host still constructs the
provider/header facts and preparation context and retains its stat memo.
The native fold is tested against Python for byte-compatible keys and
independent invalidation. Per-node system hashing is a transitional cost;
it must be measured before making native external identity folding default.

### Native manifest assembly and preparation receipt codec

The native manifest operation selects the generic input domain (or accepts
explicit adapter scope), captures hashes, and computes tool/source identities.
It retains the host runtime observation and mandatory final re-observation.
The preparation receipt codec uses the same sorted ASCII-escaped canonical
JSON as Python for strings, integer stamps, containers, booleans and null.
Native reads verify the payload digest and receipt metadata; writes stage
beside the destination, synchronize file data and rename. Differential tests
cover Unicode, large exact timestamps, explicit scope, both receipt readers,
and payload tampering. The host still owns preparation coverage decisions,
stat memoization, and project-specific configuration.

### Native auxiliary execution and publication gate

The native backend computes auxiliary identities and executes checked command
obligations in their supplied replay environment. The host continues to select
checks, interpret their results and handle project-specific callbacks. Final
publication is batched in one native call after manifest and external inventory
re-observation. The native gate checks the dependency trace, fresh policy and
publication membership, stages each qualified entry, retains local hits, and
writes the preparation receipt. Per-entry replacement is not an atomic multi-
entry database transaction: failed IO can leave a subset of qualified evidence,
but the host cannot report success on a failed publication. Retention pruning,
runtime observation, and project-specific check semantics still belong to the host.

### Shared live verification

The watcher is now part of the reusable package. Use `lean-verify --root
/path/to/project watch --once`, `watch`, `status`, or `explain`. The GIR
adapter retains its historical private directory, report name, and command.
The generic service uses a detached private worktree and a private writable
bank, with its original bank as read-only evidence. The native backend
computes snapshot identities, current-status and retry/poll decisions, and
atomically writes state; its status predicate has a kernel-checked theorem.
The source capture, worktree/dependency copying, exclusive writer lock and
polling loop remain in the transitional host, rather than duplicate unsafe
workspace operations in a second runtime. Native-backed live tests exercise
edits, failed checks, evidence mutation and lock contention. No hosted
qualification receipt is issued by a local watcher.

### Native private worktree preparation

The selected native backend now validates staged snapshot hashes and prepares
only a canonical detached private Git worktree under .lake. It checks repository
identity before reset/clean, rejects redirected destinations, copies captured
bytes and executable modes, and rehashes the copied sources before committing.
The host independently captures the resulting manifest before invoking checks.
Private Lake dependency copies are staged in the native backend and reused by
lockfile identity. The caller still owns stable source-byte capture, the
exclusive OS lock and continuous polling; these are not claimed migrated.

### Native stable capture and watch supervisor

The native watcher observes the Git index, checks ordinary canonical files,
batches OS stat and SHA-256 observations, verifies staged bytes, and compares
a second complete manifest before handing captured data to the adapter.
The production watch loop is a Lean supervisor under GNU flock, using the
same kernel advisory lock as the reference host. It polls with a monotonic
clock and invokes the policy callback only after change or periodic probing.
One-shot success requires the original and returned snapshot identities
still match. The callback remains Python for project-specific qualification,
external evidence checks and report interpretation. Injected test runners
continue to use the reference loop for differential coverage.

### Consolidated native execution path

Local and external module keys use one native closure fold, preserving the
reference encoding. Module receipt discovery is batched across all read-only
and writable banks; retention pruning is native and restricted to historical
entries of the writable bank. The full and incremental hosted jobs select
the same compiled native engine tested by their real-Lean regression step.
The Python reference remains selectable for differential tests. This is not
yet an autonomous native verifier: manifest policy selection, preparation
coverage, runtime observation, adapter callbacks and transaction dispatch
remain in the host. Full GIR qualification is intentionally deferred until
consolidated merge readiness.

### Autonomous native qualification (initial supported scope)

```sh
lake build
.lake/build/bin/lean-verification-plan qualify /path/to/project incremental
.lake/build/bin/lean-verification-plan qualify /path/to/project full
```

The compiled executable implements the complete qualification transaction for
standard dependency-free Lake projects. It validates explicit library globs
and safe options, captures the actual pinned runtime and tracked inputs,
constructs a dependency graph from checked source bytes, runs isolated replay,
checks the existing transitive axiom auditor, re-observes inputs, and publishes
qualified evidence. Full mode also runs standalone Lake acceptance and never
reuses receipts. Cold/warm/edit/full and bad-axiom/hidden-source tests invoke
the binary directly. Only simple path globs (*, ?, **) are supported. External
packages and GIR-specific policy still require the hybrid entry point. The
new autonomous runtime uses a distinct content identity context and a private
native bank: historical host receipts are not silently rekeyed or pruned.
The same single-writer trust assumption as the hybrid bank still applies.
This entry point is experimental until real-Lean qualification succeeds.

### Certificate serialization

The engine emits canonical `schema`, `kind`, `subject`, `evidence`
envelopes. Module, auxiliary and external-preparation receipts validate their
exact content identities and payload hashes. Old schemas are cache misses,
not accepted by a compatibility reader. A generic verification report
includes the existing checked qualification graph in
`evidence.verification.certificate_graph`. Project adapters can emit their
own informational report kinds using the same codec; these do not authorize
cache reuse or hosted promotion.

Native replay is opt-in until the integrated targeted checks qualify. The native
and reference evidence readers use the same canonical schema; superseded
schemas are cache misses rather than alternate trust paths.


## Advisory consolidation discovery

After building the current project with Lake, discover groups from every
configured module without specifying any module pair:

```sh
lean-verify --root /path/to/project consolidation --out candidates.json
```

For GIR, use the existing module catalog (GIR library by default, optionally
all registered modules including tests and vendored libraries):

```sh
python scripts/verify.py consolidation --out candidates.json
python scripts/verify.py consolidation --all-registered --out all-candidates.json
```

The shared inspector reads the loaded Lean environment, attributes declarations
by module ownership, normalizes binder names and universe parameter names,
and groups theorem statements and definition type/body pairs using expression
keys. A second heuristic pass abstracts local constants consistently within a
declaration, preserving repeated references, so similar implementations with
different local dependencies are discoverable. Direct reference counts count
distinct visible in-scope users, including references in available bodies.
Reports list actual declaration names and modules, not inferred source pairs.
Constructor, recursor, inductive, opaque and axiom declarations are not direct
consolidation candidates. Unavailable private bodies cannot be inspected.

This is an advisory report, not a verified equivalence certificate or a source
rewriter. Structural matches do not cover all definitionally equal terms;
shape matches may be unrelated mathematically. Use the current compiled
environment; the command does not build or independently qualify its objects.
Before removing a declaration, verify a typed replacement, migrate its users
and attributes as needed, and run targeted compilation of affected modules.
No report may authorize acceptance or deletion by itself.

### Integration with structural proof optimization

The uploaded structural-complexity v0.16 archive supersedes the earlier
Levin-style ranking. Its closed and open-context generalizers are now one
`LeanVerification.AntiUnify.propose` operation in `AntiUnify.lean`, returning
a typed `Proposal`. Closed terms need no separate implementation. The old
interactive probes and mutable result references have been removed. The
`DeclarationProposal.lean` adapter opens the leading declaration lambdas
in a common local context, invokes `propose`, and
kernel-checks a helper and each specialized wrapper in a disposable
environment. Direct references back to originals are rejected.

```sh
python scripts/verify.py consolidation --propose --out candidates.json
lean-verify --root /path/to/project consolidation --propose --out candidates.json
```

The report supplies the helper type, value, wrappers and captured-parameter
count, or a reason why the proposal was not verified. Exact matches remain
discovery-only. The original anti-unifier supports monomorphic terms with a
common constant-headed application, not arbitrary higher-order
generalization; unsupported groups remain advisory. Private/opaque proof
bodies, universe-polymorphic declarations, different telescope shapes and
some groups with differing root applications may not be supported.

A verified expression-level proposal is not yet a verified source migration.
Transitive dependencies, module imports, attributes, computability,
source re-elaboration, and affected-module qualification still matter.
The optimizer's v0.16 source ranking is lexicographic (selector-normalized
structural units, unnormalized parser units, synchronous frontend heartbeats).
The selector-normalized counting core now folds Lean's native syntax in
`lean/StructuralScore.lean`. It imports the baseline environment once and
derives the lexical vocabulary from that environment; candidates must have
the identical ordered imports, import flags and module mode. Commands are
counted during parsing, with no intermediate syntax-tree or vocabulary
export. Only aggregate measurements are serialized.

From the target project's Lake environment:

```sh
lake env lean --run /path/to/StructuralScore.lean Baseline.lean Candidate.lean
```

This is a parse-only comparison: no fabricated heartbeat field and no
claim that the candidates elaborate. It preserves the v0.16 normalization
rules and defines the lexicographic rank with actual supplied frontend
heartbeats. Compare only within the same pinned environment. Fixed-parser
limitations (including syntax introduced by local commands) remain.
The previous scorer reproduced the archived v0.16 baseline
(782, 729, 164692138); the native scorer still needs a replay of the full
archived Mathlib benchmark. GIR before/after frontend measurement and
affected-module qualification remain outstanding. No alternative Python
scoring implementation is retained.

### Observe structural units during qualification

On Linux, opt in to the compiler's module-linter hook:

```sh
python scripts/verify.py incremental --structural-out measured.json
lean-verify --root /path/to/project incremental --structural-out measured.json
```

The pinned compiler loads a read-only scoring plugin for fresh replay jobs
(both scheduler paths). It folds the already-parsed module commands and
derives the vocabulary from imported constants in the final environment.
No separate parsing or elaboration of those sources is needed, including
syntax introduced by earlier commands. The same fold serves the optional
parse-only prefilter. The report is written only after qualification succeeds;
cache hits remain explicitly unmeasured, and totals cover measured modules
only. A complete report requires a fresh run. Dependency identities and the
external environment identity are recorded to guard comparisons. Do not
compare modules with different import vocabularies as though they were fixed.

The standard asynchronous compiler does not expose the archived synchronous
frontend heartbeat total through this linter interface. The report therefore
marks heartbeats unmeasured; it is not a complete v0.16 rank. Instrumented
wall-time/RSS measurements do not enter ordinary scheduling telemetry. The
plugin is opt-in and neither replaces the compiler nor changes acceptance
criteria. It is not proof evidence. The native scheduler and full GIR replay
still require end-to-end qualification.


### Demand-directed optimization discovery

After compiling the project, run:

```sh
lean-verify demand --module GIR.Complexity.Geography.PolyTPreparationRun
```

Omit `--module` for the entire project; repeat it for multiple targets.
The qualification-module catalog remains the dependency scope even when the
report targets only one module. The pass uses elaborated declaration bodies,
not source text. Findings include branch-specific dependency summaries,
replication, constant maps, comparisons with materializing arithmetic,
filtering of materialized inputs, and materializing arguments passed to
branching definitions. The bounded dependency look-through is three edges;
the findings are intentionally incomplete heuristics, not runtime proofs.

For a nondependent conditional whose let-bound value occurs in only one
branch and not in the condition, result type or decision evidence, the pass
also proposes sinking the let into that branch. Lean checks the full original
definition's equality to the candidate in a disposable kernel environment.
No source is rewritten, no runtime improvement is claimed, and a
kernel-checked proposal does not replace compilation or the machine witness.
Use the existing witness synthesis and incremental qualification when
adopting a proposal. A report cannot justify changing a representation's
type or its dimensions: those need an explicit semantic refinement theorem.

The initial target is GIR preparation: distinguish materialization before
branch selection, constant geographic vectors and huge comparisons, before
attempting the direct-branch refinement. The generic pass does not hardcode
GIR declarations.

#### Projection-sensitive summaries

Each candidate includes `fieldDemand.arguments` in elaborated telescope order
(including implicit arguments), plus an `all` summary and, when the outer
conditional is exposed, separate `guard`, `then`, and `else` summaries.
A use has a zero-based argument index and a path of structure names with
zero-based field indices, for example `["Prod.1", "Prod.0"]`. An empty path
means whole-value demand, not an unused value. Constructor projections
select just the corresponding actual argument. Safe first-party calls and
lets are symbolically expanded up to five steps. Summaries list reached
first-party calls, recognized materializers, unexpanded first-party calls,
and a node-budget truncation flag (20,000 visits per summary).

This remains advisory semantic reference analysis, not native strictness
analysis or a machine resource certificate. Unknown applications conservatively
consume all arguments; their internal costs are not inferred. A missing
materializer or field is not proof of non-evaluation. Nested branches are
joined in a summary rather than producing independent path conditions.
In particular, a width used in the guard through `List.length` still appears
as demanded until a separate certified cardinality/threshold rewrite is
available. No source is changed by this analysis.


#### Information-level observations

Field summaries now include `observations`, with the same argument/path
indices and a mode of `full`, `cardinality`, or `emptiness`. List length
and emptiness observations pass through safe first-party calls, projections,
and list maps. A list map's mapping function is semantically irrelevant to
these two observations, although a native eager implementation may still
evaluate it. Recognized observer declarations are also reported separately.

The independent `observationProposal` can contain a kernel-checked candidate
that removes list materialization under a length or emptiness observation.
It uses a restricted set of Lean's existing list lemmas (length of replicate,
range, map and append; emptiness of replicate and map). Safe producer aliases
are unfolded only under recognized observers, with at most five levels of
alias expansion or let substitution along a path. Simplification is capped
at 20,000 steps. The kernel checks equality to the entire original
declaration. A null proposal does not establish optimality. For example,
`(width n).length` may simplify to `n` when `width` is a first-party
alias for `List.replicate n ()`.

The pass also specializes bounded chains of first-party calls that reach a
recognized observer, reducing known constructor projections and exposing
parameter records only along those projections. Other calls are not
unfolded by this pass. Expansion is limited to eight steps along a path
and 20,000 visited expression nodes (exhaustion produces no proposal);
observer reachability uses a bounded declaration-reference walk. The
existing list-lemma simplifier and whole-declaration kernel equality check
remain the acceptance boundary. It does not certify indexing, support or
aggregate observations. Let substitution can change sharing;
the equality check certifies semantics, not resource improvement. A mixed
use of a list can retain its materialization, and machine witness synthesis
and resource comparison remain necessary before adoption.
