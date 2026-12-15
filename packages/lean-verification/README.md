# Lean verification

An independent Lake package and transitional Python host for incremental,
receipt-backed Lean qualification. The host has no third-party Python dependencies. The current backend targets
Lean 4.36's compiled module format and standard Lake package layouts.

Install locally: `python -m pip install ./packages/lean-verification`.
The project supplies its tracked Lake configuration, toolchain pin and Lake
lockfile. No separate verifier configuration is required. The typed
`LakeWorkspace` library resolves the actual root libraries and local imports
without materializing dependencies. Both verification entry points enforce
complete tracked Lean source coverage and a strict option policy.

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

## Single-compilation qualification

For a pinned workspace whose Lake module inventory and compiler options match
the qualification policy, the opt-in transaction is:

```sh
lean-verify --root /path/to/project full --qualify-compilation \
  --log-dir .lake/qualification-logs --report .lake/qualification.json
```

GIR exposes the same flag through `python3 scripts/verify.py full`.
Use a clean checkout with an empty local `.lake/build` (move a warm
build aside explicitly; the verifier never deletes it). External artifacts
are prepared and checked before the local compile and may not change during
qualification. The local Lake build disables the artifact cache; the build
log, resolved module scope, generated setup files/options, and all expected
local Lean artifacts are captured. The captured artifacts are isolated for
the mandatory transitive axiom audit and project-specific fixture/report
checks. Source and external input identities and the isolated object inventory
are revalidated before evidence publication.

The transaction trusts the pinned Lake scheduler, Lean executable and kernel,
host filesystem and runner isolation, as does the source replay path. It is
not a proof of source-to-object correspondence for arbitrary externally
supplied objects. It never accepts a prebuilt local artifact or a warm local
build as freshly compiled. The compilation evidence namespace is distinct
from independent source-replay receipts. No source module is re-elaborated
after the successful local Lake compilation in this mode.

This mode is deliberately not yet the hosted main-branch acceptance default.
The real workspace and negative integration checks must qualify before the
old double-compilation path is retired.

## Native migration

Build the native qualification core (Lean 4.36.0):

```sh
cd packages/lean-verification
lake build
printf '%s\n' '{"required":["A","B"],"receipts":["A"]}' | .lake/build/bin/lean-verification-plan
```

The importable Lake workspace library serves the native executable and the
transitional host's interpreted bridge. JSON is an export format, not a workspace input. The native protocol also accepts `topological`,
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
standard dependency-free Lake projects. It consumes typed Lake modules directly,
validates safe options, captures the actual pinned runtime and tracked inputs,
constructs a dependency graph from checked source bytes, runs isolated replay,
checks the existing transitive axiom auditor, re-observes inputs, and publishes
qualified evidence. Full mode also runs standalone Lake acceptance and never
reuses receipts. Cold/warm/edit/full and bad-axiom/hidden-source tests invoke
the binary directly without any parallel verifier configuration. External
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
environment. Transitive references back to originals are rejected, with a
fail-closed dependency traversal budget. Each proposed replacement is
also checked as a declaration at its original type and kind; its axiom
set may not grow.

```sh
python scripts/verify.py consolidation --propose --out candidates.json
lean-verify --root /path/to/project consolidation --propose --out candidates.json
```

The report supplies the helper type, value, wrappers and captured-parameter
count, or a reason why the proposal was not verified. Exact matches now offer kernel-checked aliases to an earlier public safe
representative (including universe-polymorphic definitions and theorem
statements). Reuse may not add axiom dependencies. Same-module and backwards
reuse are conservatively rejected until source ordering is established. The typed anti-unifier supports explicit universe parameters, aligned by
position, and dependent disagreement types. Captured local declarations
are deduplicated and sorted by dependency order. The new typed-application
index groups safe public declarations by normalized full type, universe
arity, constant application head and application arity; unlike exact and
local-constant shape groups it can find differing literals or subterms.
Oversized buckets are deterministically divided into overlapping windows
of at most eight declarations, with an oversized-bucket count in the
report. It does not enumerate all subsets or guarantee completeness.
The original restriction to common constant-headed applications remains;
private/opaque bodies, incompatible telescopes, differing head constants
and arbitrary higher-order generalization may not be supported.

A verified expression-level proposal is not yet a verified source migration.
Module imports, source ordering, attributes, computability,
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


### Canonical import inspection

Extend the existing LakeWorkspace.inspectHeader operation, not a separate parser.
Workspace inventory carries import-only classification directly. Standalone
header queries use the same shared Lean operation through WorkspaceExport
or the native verifier. Module mode, prelude and body commands are not
ordinary import-only roots. Focused selection reuses Lake's parsed headers.
Direct Lake-compilation qualification is retained; structural observation
currently instruments replay only and refuses the combined option rather
than launching a second compilation.


### Isolated source descent

Run from a clean committed checkout with the ordinary dependencies and
discovery objects already prepared:

```sh
python scripts/verify.py consolidation --propose --preview-exact 10 --preview-helpers 10 --qualify-descent --out /tmp/descent.json
lean-verify consolidation --propose --preview-exact 10 --preview-helpers 10 --qualify-descent --out /tmp/descent.json
```

Use the GIR entry point for GIR, retaining its normal fixtures, blueprint
and other acceptance checks. The generic entry point uses its normal
generic adapter. Preview generates and checks restricted plain exact-alias
edits and same-module generalized helper edits. Both are represented by the
same hash-bound source replacement and reported in `sourceDescent`, with a
`kind` of `exact` or `helper`. Qualification selects the greatest measured reduction
from the successful previews, binds the original and edited bytes, and
creates a detached worktree. The external package cache is independently
copied (reflink where supported); redirected or linked package caches are
refused. Original success receipts are read-only. Both baseline and
candidate use the same private writable receipt bank and ordinary
incremental replay. Cache misses still compile normally.

Replay has one replacement-observation hook for both kinds. It checks an
exact alias in the actual qualified environment on both revisions, or saves
the helper baseline module's qualified objects and compares them to the
candidate's qualified objects with the existing round-trip checker. The
saved objects are hash-checked before comparison. Both kinds bind source
digests, imported module identities and external identity; semantic checks
reject added axiom dependencies. Replay remeasures the existing fixed-import
source score and refuses a tie or regression. Observations are written only
after mandatory replay succeeds.
The output includes the candidate patch and both observations; it is
not a standalone qualification receipt. Without `--adopt-branch` no
branch is created. To retain the qualified candidate as a new local
branch, add `--adopt-branch descent/first`. Existing branches are never
overwritten, the original checkout is not changed, and nothing is pushed.
The temporary receipt bank is discarded when the invocation ends. This
transaction is local-only and defaults to one replacement. `--qualify-exact`
remains an alias for `--qualify-descent`; enabled preview budgets determine
which replacement kinds are considered. Add
`--descent-steps N` for a bounded multi-step run. After each successful
candidate replay (unless the step limit is reached), discovery and source
previews run against its actual qualified import objects, before those
objects are released. The next report must match the replay source key,
original discovery scope and both preview budgets. All steps share one detached
worktree, copied external packages and writable receipt bank; only the
final commit can be adopted. If any step fails, no branch is adopted.
The first round still uses the ordinary already-built discovery preview;
its baseline and candidate are rechecked against qualified objects and scores.
A run stops at the step limit or when no improving preview is found.
The latter does not prove local optimality: discovery and preview budgets
are finite. Exhaustive search and heartbeat tie-breaking remain unsupported. Scores cover the edited source
module, not a global proof-time or machine-resource comparison.


### Generalized helper source previews

```sh
python scripts/verify.py consolidation --propose --preview-helpers 10 --out /tmp/helpers.json
lean-verify consolidation --propose --preview-helpers 10 --out /tmp/helpers.json
```

The same anti-unifier emits a source plan for safe monomorphic definitions
in one module and namespace. The existing native source locator inserts
one helper ahead of the earliest member and replaces each body using its
original explicit binder names. It preserves signatures, imports, and
text outside the edited body spans. The whole-module source score includes
the cost of the helper; ties and regressions are not compiled.

The two variants are compiled separately using the same module options
and imported objects. The round-trip checker requires the same import
closure and resolved import paths, exactly one added declaration, unchanged
unrelated declaration types and bodies (and definition hints/safety), a
kernel-checked helper, definitionally equal replacement bodies with their
original types, and no added axiom dependencies. Only common imported
constants and the new helper may occur in the replacement expressions.
The checker intentionally rejects unsupported declarations and local helper
dependencies rather than guessing about their ordering.

Helper previews now appear in the common `sourceDescent` report and can
participate in the same incremental qualification and adoption loop as exact
aliases. `--preview-helpers` alone enables helper-only descent; combining both
preview options enables mixed descent. Implicit binders, universe-polymorphic source insertion, auxiliary declaration
changes, and richer source scopes remain future work. The full production GIR replay
integration still requires end-to-end qualification. The current implementation
does not establish a source-level global optimum or resource improvement.


### Cross-module helper placement

When generalized helper previews are enabled, the common `sourceDescent`
report also contains `crossModulePlacements`. Typed anti-unification
now emits source plans across modules and namespaces, with the owning
modules of all direct constants in the actual elaborated helper type and
value. Private, internal or unowned references do not yield source plans.
The discovery header exports the actual imported environment's direct
import graph, including external modules.

Placement uses the existing project graph and graph utilities. It checks
source imports against compiled imports, restricts potential hosts to the
selected scope and library, intersects the prerequisite closures of all
member modules, and requires every helper dependency to be in the host's
strict imported closure. A host that owns a required declaration is
reported separately as needing source-order evidence. Existing import
edges are unchanged. Feasible hosts are ranked by the number of project
modules in the union of the reverse dependency closures of the host and
members, then by preference for a member module and deterministic name
order. The selected host's entire affected closure is reported.

Placement rows remain advisory; the helper preview driver attempts a
source bundle for each graph-feasible placement. Reachability does not
certify public re-export or lexical visibility. The native parser inserts
a rooted helper declaration before the host's first member, or appends
it in a host without members, and replaces each original member's body.
Both variants compile in dependency order, including affected intermediate
modules imported by the edited modules. Actual compiled comparison is
required. Cross-library placement, host-local ordering requirements and
import-changing placement remain excluded.

A successful preview is a `helper-bundle` row in the common
`sourceDescent` pool. It contains an atomic collection of tracked source
edits with original/candidate hashes, per-module scores and their sum.
The ordinary transaction validates all edits before writing any file,
commits exactly those files in the detached worktree, and verifies every
committed byte. The shared replay observation retains hash-bound baseline
objects for the intersection of the edited modules' prerequisite and
reverse-dependent closures. This includes intermediate importers, even
when their source is unchanged. The generalized helper round-trip checker
compares the retained declarations, requires the same imports and
ownership, checks the new helper and each replacement in the baseline
kernel environment, and rejects added axioms or unrelated declaration
changes. Regular reducibility heights may be recomputed by compilation;
the reducibility category is retained. Unedited dependency identities
at the retained boundary and the external environment must remain fixed.
Both source variants are rescored with the baseline import vocabulary so
the newly visible helper cannot change the scoring dictionary.

All ordinary downstream qualification checks still run. The semantic
comparison is restricted to the retained module set and named
specializations, not arbitrary downstream elaborator metadata or runtime
resource certificates. The bundle can compete with exact aliases and
same-module helpers using the same score and adoption gate. The helper
budget separately bounds same-module previews and cross-module placement
reports; failed or non-improving bundles never enter qualification.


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
