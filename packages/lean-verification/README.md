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

## Declaration database

After compiling the project, export the shared elaborated declaration catalog:

```sh
lean-verify --root /path/to/project catalog --out /path/to/project/.lake/declarations.sqlite
```

The command prints the observation's snapshot identifier. SQLite stores
selected modules, declarations and direct references. References outside the
selected module scope are explicit boundary stubs. Repeated identical
observations are idempotent; different observations are separate snapshots
in the same database.

Schema 5 content-addresses full declaration records (name, module, kind,
printed type, visibility, kernel/compiler metadata, sorted direct references,
expression IDs and ordered recursor rule IDs). A snapshot contains membership
links to shared records, using an integer storage key for each unique record.
The edge and expression-link tables belong to those records, not to snapshots.
Record identity is separate from semantic equivalence; even a display-only
edit can create a new record. The existing `declaration`, `reference`,
`declaration_expression`, `declaration_metadata`, and `recursor_rule_expression`
relations remain available as read-only views. Foreign keys enforce member
ownership and record/expression links; the publication transaction checks that
all reference targets belong to the snapshot. Reverse-reference and
expression-user indexes operate on shared records. A record identity hit
requires exact equality of all fields and links, not just the hash.

Existing schemas 1–4 migrate on the next catalog insertion in a single
transaction. Before removing legacy tables, migration checks that the old and
new relational projections agree in both directions and checks foreign keys.
A failed migration rolls back, including its schema version. Snapshot IDs,
bindings, expression IDs, and absent historical observations remain unchanged.
An exact read-only reuse can still read a schema-4 catalog without migration.
Migration can temporarily increase file size; freed pages are reusable by
SQLite. `VACUUM` is optional after closing other readers/writers if reclaiming
physical disk space is desired. Allow sufficient disk space and back up
important catalogs before migration.

For example, inspect declarations and their direct dependents:

```sql
SELECT d.module, d.name, count(r.source) AS users
FROM local_declaration d
LEFT JOIN reference r ON r.snapshot = d.snapshot AND r.target = d.name
WHERE d.snapshot = :snapshot
GROUP BY d.module, d.name
ORDER BY users DESC, d.name;
```

The Python `declaration_store.closure` helper provides forward and reverse
reachability over observed edges, including cycles. A missing path does not
prove mathematical independence: external stubs are not expanded. The
pretty-printed type is display data, not a semantic fingerprint. Snapshot
keys bind observed rows and captured source/tool identities; they do not
establish that existing compiled objects match source or were kernel-replayed.
The database is advisory and never supplies qualification receipts.
Use the existing acceptance and axiom inspectors for those obligations.

The statement-only export has been retired. GIR editorial classification
and relational ingestion consume the same catalog records and validator.
Classification of qualification targets observes their fresh, isolated
compiled environment directly; it never reads a cached advisory snapshot.
Direct reference deduplication is performed once by the shared Lean inspector,
including for closure, acceptance and consolidation analysis. Full transitive
external axiom and acceptance checks remain native and are not replaced by
SQLite boundary stubs.

This is an initial projection, not a replacement for the Lean environment.
The catalog command additionally records normalized expression DAGs for types
and available values. Normalization strips binder names and expression
metadata and aligns universe parameters by position; binder annotations,
let dependency flags, constant names, literals and universe structure are
retained. A single normalization implementation also serves consolidation's
exact and local-constant shape candidates. Candidate grouping still uses
Lean's existing coarser expression equality and its original theorem/body
policy; it is not a substitutability proof.

`expression` stores one SHA-256-addressed canonical DAG per distinct payload;
`declaration_expression` links types and available values across snapshots.
An existing catalog migrates transactionally without filling in unobserved
historical identities. Missing value links (e.g. axioms and inductives)
do not stand for empty expressions. Generated declaration metadata,
recursor rules, reducibility, compiler attributes and transitive changes in
referenced declarations are not captured by these expression identities.
Do not use them to authorize reuse or prove semantic equivalence.

Example: find declarations with the same observed type expression in one
snapshot without comparing pretty-printed statements:

```sql
SELECT expression, count(*) AS declarations
FROM declaration_expression
WHERE snapshot = :snapshot AND role = 'type'
GROUP BY expression HAVING count(*) > 1;
```

The fresh classification check uses the lightweight projection of the same
catalog (no body encoding). Full-project expression export performance and
structural-score migration remain unqualified.

Local storage tests: `PYTHONPATH=packages/lean-verification/src python scripts/test_declaration_store.py`.
The existing statement-inventory fixture also exercises the compiled exporter.

### Read-only expression analysis

```sh
lean-verify catalog --out .lake/declarations.sqlite --profile SNAPSHOT
lean-verify catalog --out .lake/declarations.sqlite --compare OLD NEW
```

Profiles measure each distinct normalized expression DAG once per report:
shared DAG nodes, expanded expression-tree nodes (without materializing the
tree), and depth. These are elaborated expression metrics, not the existing
selector-normalized source-token score, compilation cost, or runtime bounds.
Missing expression observations are reported separately, not counted as zero.

Comparison requires identical selected module scopes. It matches declarations
by name and reports observed type/value identity changes, coverage changes,
module/kind/visibility changes, reference changes, additions and removals.
Display-only changes with complete matching expression observations are
separated. The existing recursive SQL reachability query supports multiple
roots and computes affected names separately in each snapshot. This is
advisory impact analysis over observed edges, not sound receipt invalidation:
external declarations are not expanded, declaration metadata may be
unobserved, and tool-context changes are flagged rather than ignored. Do
not infer mathematical equivalence, safe reuse, or independence from the
absence of a reported change. Reports open the database read-only.

Targeted tests: `PYTHONPATH=packages/lean-verification/src python scripts/test_catalog_analysis.py`.

### Indexed anti-unification discovery

After observing the compiled project with `lean-verify catalog --out DB`,
reuse its expression and reverse-reference indexes:

```sh
lean-verify consolidation --catalog DB --snapshot SNAPSHOT --propose
```

The same captured source/tool identities and module scope are required.
SQLite selects eligible definitions and theorems belonging to repeated
strict normalized type identities and counts their direct users. The existing
Lean discovery pass resolves these names in the imported environment,
retaining the full local-name scope for shape normalization, then runs the
same exact/shape/application grouping and kernel proposal checker on the
selected declarations. No separate anti-unifier or expression decoder is
introduced. The database is opened read-only; candidate names cross the
process boundary as data, not interpolated source.

This is a deliberately incomplete filter: types that differ under strict
identity but match after abstraction of local constants or under Lean's
coarser expression equality may be missed. The report marks
`discoveryComplete: false` and identifies snapshot-derived user counts.
Omit `--catalog` and `--snapshot` for the unrestricted discovery pass.
Neither path proves source-to-object correspondence or safe source
replacement; actual replacements still require qualification. No full-GIR
performance gain is claimed.

### Dependency-sensitive declaration identities

```sh
lean-verify catalog --out .lake/declarations.sqlite --identities SNAPSHOT
```

The report derives observed identities from the expression, reference and
kernel metadata relations; it does not require another stored declaration
inventory. The shared graph module partitions the observed graph
into strongly connected components and orders the condensation graph with
the existing topological sorter. Each component hashes its sorted member
records, internal reference edges and already-computed prerequisite
identities. Member identities include their own names and component identity.
A changed member changes the entire component and all observed transitive
users. Unrelated source revisions alone do not invalidate every identity;
tool-context changes do.

External boundary names are not hashes of individual external declaration
content. Missing type/value or kernel metadata observations propagate as
coverage gaps through the component graph. Selected compiler attributes are also observed as described below. Other
environment extensions, compiled IR and independent source/object correspondence
remain outside the observation. Equal identities never
authorize qualification reuse, even if the reported per-declaration coverage
gap list is empty.

The existing comparison report now includes
`observed_dependency_identity_changes` for declarations common to both
snapshots, reusing its already-loaded rows and dependency edges. It retains
the separate direct-change and reverse-reachability fields; tool changes
affect the new identities even if the observed local expressions did not
change. The existing content-bound replay receipts are unchanged. The
external module closure identity machinery supplies the binding described
below.

Targeted tests: `PYTHONPATH=packages/lean-verification/src python scripts/test_dependency_identity.py`.

### Observations from a qualification transaction

```sh
lean-verify incremental --catalog-out .lake/declarations.sqlite
lean-verify full --catalog-out .lake/declarations.sqlite
```

The optional catalog observation runs inside the same isolated compiled
environment as the mandatory qualification audits, after the existing
qualification trace has been checked. It compares actual local artifact
hashes with the object inventory bound to the transitive-axioms obligation,
before and after inspection, and revalidates existing external preparation.
Publication of the catalog follows the existing qualification publication.
No new success receipt, checker, or qualification bypass is introduced.
A failed catalog write can leave successfully published qualification
receipts; the advisory SQLite database is not a second acceptance gate.

The snapshot records the existing module keys, local artifact inventory
digest, external preparation key, resolved external root identities and
identity mode, axiom obligation key, and compilation key when applicable.
The catalog schema migrates in place; historical observation IDs are
preserved and historical bindings are not fabricated. A standalone
`catalog --out DB` observation remains unbound.

For bound snapshots the observed identity of an external declaration
stub incorporates the whole prepared external context, including the
existing resolved root keys. Thus an external content change affects
observed transitive users, rather than treating an external name as an
unchanging identity. This is intentionally coarse: individual external
declaration content, environment extension state beyond observed reducibility,
core artifact byte
coverage beyond existing preparation policy, and independent source/object
correspondence have not been established by this database. A binding
references a transaction; reading the database does not revalidate the
referenced receipts. Its identities remain advisory and cannot authorize
qualification reuse. Changed local object bytes are retained in snapshot
provenance without automatically attributing the change to every declaration
in that object.

Targeted regression: `PYTHONPATH=packages/lean-verification/src python scripts/test_catalog_binding.py`.

### Kernel declaration metadata

Expression-bearing catalog observations include the fields of every
`ConstantInfo` variant in the pinned Lean 4.36.0 toolchain. Structural
names and universe arity are retained; universe parameter renaming follows
the existing normalization. The snapshot also records the reducibility
status in the imported inspection environment, not an assertion about
all historical local or scoped attributes.

Definitions retain kernel reducibility hints (including regular height),
safety and mutual-block membership. Theorems and opaque declarations retain
membership and, where applicable, safety flags. Inductive, constructor,
recursor and quotient metadata retain the native discriminants and fields.
Recursor rule order and constructor/field descriptors are recorded; each
right-hand side links to the same content-addressed expression table used
by types and values. The shared reference inspector includes the recursor's
mutual inductive family as well as references in its reduction rules.
Mutual definition membership is observed metadata, not automatically a
kernel dependency edge.

Existing databases migrate in place without fabricating observations.
The profile includes recursor RHS expression measurements. Comparison
distinguishes changed kernel metadata from newly available metadata.
Missing kernel metadata propagates explicitly through dependency identities;
fresh replay-bound observations require metadata on every exported row.
No change is made to the authority of existing qualification receipts.

The local projection does not capture every environment extension,
compiler attribute, executable lowering, or external declaration body.
Complete ConstantInfo field coverage is not a sufficient proof of safe
declaration-level reuse. Inspectors and storage validation remain advisory.

The imported-environment regression in `scripts/test_statement_inventory.py`
checks metadata-only reducibility edits and ordered recursor expression
identity. The existing cached preflight covers the catalog migration tests.

### Selected compiler-facing environment extensions

The expression-bearing catalog observes compiler attributes directly from
the pinned Lean environment, not from parsed source annotations. The
`compilerMetadata` observation includes the inline variant, specialization
argument positions and suppression flags, extraction and noncomputability
flags, meta marking, ordered extern entries and exported symbol, implementation
override, active compiler simplification replacement and theorem, initialization
hooks, and projection metadata.

The observations occupy an optional compiler section in the existing
declaration metadata payload. No separate catalog or schema migration is
needed. Historical records without the section retain their observation IDs
and explicitly report missing compiler metadata. New replay-bound exports
require the selected observations on every row.

Implementation, compiler rewrite, initialization and projection targets are
derived directly from the observed metadata. The identity analysis uses
their union with the logical reference graph, including external stubs for
compiler-only targets. The shared SCC algorithm handles cycles in this union.
The ordinary SQL reference relation, logical closure reports, candidate
user counts, and mandatory axiom inspection remain unchanged. The comparison
report's `affected_old` and `affected_new` still describe reverse reachability
in the logical graph from observed direct changes; use
`observed_dependency_identity_changes` for the combined observed graph.

These observations describe the *imported inspection environment*, not the
historical state at each compilation command. Later attributes need not
retroactively change already-generated code. In particular, extern entries
identify symbols or templates, not the implementation bytes or correctness
of native code; their unbound-code coverage gap propagates to users.
Attributes applied to declarations outside the selected module scope,
unobserved environment extensions (including arbitrary plugin state),
generated IR, native code and historical compiler options still require
separate evidence. No executable equivalence or safe declaration-level
qualification reuse follows from matching identities.

The existing imported statement-inventory regression exercises
`implemented_by`, `csimp`, inlining, specialization, extern/export,
projection, initialization, and metadata-only changes. An implementation-only
dependency change must affect its observed executable users without adding a
logical dependency.

### Lowered IR from the same qualification transaction

The optional `incremental/full --catalog-out DB` export now also observes
the native `Lean.IR.Decl` entries already present in the isolated imported
objects. The same inspector process emits the declaration and IR observations;
it does not recompile project sources, run another lowering pass, or parse
printed IR. For legacy modules the entries are stored in `.olean`; for module
mode they are loaded from `.ir` and `.ir.sig`. Each selected module has an
explicit symbol count, including empty modules. Missing module coverage or
required artifact bytes causes the observation to fail.

The typed, structural encoding includes parameter borrow flags, IR types,
constructor layouts, reference-count operations and all their operands,
control-flow bodies, function information and extern descriptors. It uses
the compiler's body flattening and native call-target traversal. This
encoding is transient: the catalog retains a SHA-256 fingerprint, structural
symbol name, function/extern discriminant and direct named call targets.
The actual executable representation remains in the existing artifact bank,
subject to its ordinary retention policy. The native pretty-printer is not
a fingerprint because it omits fields.

The index is stored as optional `lowered_ir` metadata in the existing
snapshot binding, with exact artifact hashes and existing module receipt
keys. Only structural names matching a kernel declaration in the same
module receive an exact declaration link. Generated helpers are independently
indexed, not attributed by guessed name prefixes. Older snapshots remain
readable without an IR observation; there is no DDL migration. The existing
`catalog --compare OLD NEW` report includes `lowered_ir_comparison` for
direct symbol additions, removals, changes and changed artifact modules.

This is a structural observation of the actual stored lowered IR, not a
proof of refinement or native execution equivalence. Equal function
fingerprints do not imply equal transitive execution: callees, dynamic
applications, foreign implementations, initialization, native lowering,
compiler context and runtime state matter. The existing logical and
compiler-attribute dependency identities are unchanged; the IR comparison additionally reports transitive named-target changes as
described below. No new qualification receipts
are issued. Standalone catalog observations do not pretend to have
qualification-bound IR. GIR-scale export costs remain unmeasured.

The imported statement-inventory regression exercises both artifact
formats, generated boxed wrappers, a real changed IR body, sensitivity to a
reference-count operand omitted by the pretty-printer, and rejection of
missing IR input coverage.

### Transitive executable identities

`catalog --identities SNAPSHOT` now includes an `executable_identities`
report whenever its binding contains a lowered IR index. The existing
`--compare OLD NEW` report distinguishes direct symbol changes from
`transitive_identity_changes` and reports affected exact-linked kernel
declarations in the old and new snapshots, including added/removed links.

Use the same dependency-component fingerprint fold for declarations and IR,
preserving the previous declaration hash encoding. Resolve named IR targets
by structural Lean name across selected modules, including generated
helpers and boxed wrappers. Recursion is handled as one strongly connected
component. An absent target is an explicit boundary; ambiguous providers
are never chosen arbitrarily and all observed candidates contribute
conservatively. Foreign implementations and unresolved targets carry
coverage gaps which propagate to transitive users. Tool context is included
for all symbols and the existing external preparation/root context for
foreign and boundary observations. Artifact-only changes remain separately
reported rather than being attributed to every symbol in a module.

These are transitive identities of the *observed named-target graph*
(including partial applications), not a complete runtime call graph.
Dynamic application targets, initialization effects, native lowering and
runtime semantics, and source origins of generated symbols remain outside
coverage. External context is coarse and is not proof of an external
function body. Equal identities do not authorize certificate reuse.
No new database schema, stored IR copy, or receipt authority is introduced.

Targeted graph regressions: `PYTHONPATH=packages/lean-verification/src python scripts/test_lowered_ir.py`.
The existing imported two-format IR fixture also checks propagation from
one changed function through its caller and both boxed wrappers.

### Incremental observation reuse

The qualified replay transaction optionally publishes an advisory catalog
with `--catalog-out PATH`. An incremental run first matches an existing
snapshot by source and tool identity, complete checked module receipt
keys, actual local object inventory, external preparation and axiom
obligation, and compilation method/key. Exact matches reuse the prior
snapshot without launching the Lean inspector. Historical observations
are reconstructed in canonical declaration order and their existing
snapshot digest is checked before reuse; publication rechecks the stored
snapshot reference. No receipt, qualification mode, or database schema
is added or weakened.

When the transaction changes, the full environment is still observed for
declaration names, ownership, type rendering, kernel metadata and compiler
attributes. For modules with matching receipt keys and digests of their
complete checked compiled artifact maps, reuse normalized type, value and
recursor-rule DAGs and direct kernel references. This requires a unique
stored origin for every declaration in the module in both the historical
and current private import environments. Lean can merge duplicate theorem
and axiom entries from separate modules; either ambiguous ownership or a
missing stored origin disables expression reuse for the affected module.
The inspector emits contextual rows and the host restores only the omitted
intrinsic fields, checking declaration coverage, structural names, kinds,
universe arities and value presence. Older snapshots without origin and
artifact provenance cannot supply reused expressions. The new optional
binding fields are covered by the existing snapshot digest; no schema
migration or change to existing snapshot hashes is required.
The stored lowered IR is narrower: with the pinned inspector/tool identity,
matching module receipt key and matching native IR artifact bytes, reuse
that module's symbol fingerprints and named-call index. Recompute its
kernel declaration links using the newly observed rows. Only modules
without a matching index are exported by the native IR observer. The
historical snapshot digest must match for each contributing index. Fresh
qualification always performs a fresh observation. These are advisory
observations, not evidence of executable equivalence.

The `Declaration catalog metrics:` log records the reuse mode, counts of
fresh declarations and reused/observed IR modules, lookup and canonical
hash validation, inspector wall time (including JSON decoding), observation
validation, IR indexing, SQLite publication time and database file growth.
Snapshot hashing preserves the original canonical hash encoding but feeds
one declaration at a time rather than allocating a whole-snapshot string.
Historical verification uses the canonical stored expression text directly,
without decoding or re-encoding DAGs. Check each distinct linked expression
ID against its payload once per pinned SQLite read transaction, then hash the
complete snapshot using the original byte encoding. A noncanonical or
corrupted stored payload fails verification. Retained declarations share one
immutable stored payload per expression ID, rather than allocating copies of
its expression tree. Publication links existing expression IDs and confirms
their exact stored bytes once per reused ID in the write transaction; it does
not insert historical DAGs or rehash them separately. Fresh expressions keep
the ordinary validation and insertion path. Historical snapshot IDs are
preserved across storage schema migrations. This does not make verification sublinear in total
canonical snapshot bytes: the existing snapshot digest still covers each
expression occurrence, and SQLite must read its payload. Partial reuse still
refreshes contextual metadata for every declaration. GIR-scale time and
memory improvement must be measured rather than inferred from the reduction
in Python expression processing.

The generic two-module qualification fixture checks cold and warm
observations, one edited importer, reuse of the untouched module's IR even
when its reducibility metadata changes, equality with an independent full
observation, and cold compilation qualification. The binding fixture also
checks legacy hash equality, tool invalidation and rejection of altered
stored observations.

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
generic adapter. Preview generates restricted exact-alias, same-module
helper and cross-module bundle edits, reported in `sourceDescent` as
hash-bound source replacements. Advisory-only preview compiles every
improving candidate as before. With `--qualify-descent`, the report
instead marks improving edits `scored-improving` and `scoreOnly: true`.
These are not checked replacements or proof evidence. The transaction
ranks them by the existing lexicographic score reduction, binds the
original and edited bytes, and creates a detached worktree. Only the
attempted replacements are compiled through the ordinary qualified replay;
no redundant isolated preview compilation is required in this mode. The external package cache is independently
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
original discovery scope, both preview budgets and the score-only policy.
The first candidate that passes the ordinary qualified replay and replacement
checks is selected, without attempting lower-ranked candidates in that round.
A candidate replay failure or a valid qualified rejection (score regression
or additional axiom dependency) is recorded in `rejectedAttempts`. A failed
process exit alone is not evidence that a mathematical replacement is false.
If both checkouts still have the expected clean committed state, the temporary
worktree is discarded and recreated at the preceding accepted revision with
freshly copied package preparation state. The private content-addressed receipt
bank is retained, and the next baseline is qualified normally. Baseline
failures, malformed evidence, changed environment identities or dirty tracked
inputs abort. Exhaustion after failed attempts returns `no-qualified-candidate`
without adopting a branch, even if earlier rounds succeeded. Only the final
commit of a successful invocation can be adopted.
The first round still uses the ordinary already-built discovery preview;
its baseline and candidate are rechecked against qualified objects and scores.
A run stops at the step limit, when no improving preview is found, or
when no ranked candidate can qualify.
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


### Demand-driven structural scoring

The selector-normalized metric is unchanged. The scorer first collects
the potentially relevant multi-component identifier prefixes from the
actual parsed commands, then intersects the imported lexical suffix
vocabulary with those queries. A one-component lookup cannot affect
path cost. A raw terminal-segment filter and a lexical suffix filter
avoid materializing unrelated declaration suffixes; quoted and dotted
name parts retain the original lexical rules. Baseline and candidate
commands share the union of their queries and the same imported
environment. The live frontend observer uses the same implementation,
restricted to imported constants as before. No elaborator name resolution
or heartbeat measurement is substituted for the lexical metric.

The differential regression compares the optimized vocabulary and all
score fields against the original eager implementation on synthetic
names, including escaped, numeric and Unicode components. An actual
GIR SignedTotals.lean run under Lean 4.36.0 also produced identical
scores with both implementations: 863 normalized units. The isolated
vocabulary stage retained 1,114,640 entries in 7.031 seconds before,
and five entries in 0.459 seconds after (single local observations,
not a controlled repeated benchmark). Import loading and source
processing still contribute to wall time. Batch comparisons retain
the parsed commands until their shared vocabulary is built; the
improved vocabulary storage does not imply a bound on total process
memory.


### Scoped import-environment reuse

The combined preview driver selects the bounded candidate set first, then
collects all scoring requests and groups them deterministically by module,
across exact aliases, helper previews and bundle parts. One-shot scoring
uses the same dispatcher. Each module group shares one native worker;
responses remain bound to their original candidate and part indices.
Candidate reports and compilation retain the original selection order.
The worker retains one immutable imported environment, keyed by the
complete fixed-parser import header comparison (module mode and imports).
A different header or failed request terminates the worker. Switching
modules starts a fresh process; the worker is released when the
scoring phase ends, before isolated compilation, source adoption or another
replay epoch.
Compilation and the kernel comparison still run in isolated processes.
No import cache is persisted or shared across qualification environments.

The JSON-lines response is bounded and timed; a timeout or invalid
response destroys the worker. The source scorer still parses and scores
each candidate with the same lexical metric and baseline environment.
In a single local GIR SignedTotals comparison, the first request took
22.431 seconds and an identical second request in the same process took
0.722 seconds, with identical full scores (863 and 903 normalized units).
This measures repeated scoring, not total optimizer or qualification
runtime. The grouped scheduler requires at most one successful worker start
per module in a round; failures can require restarts. A failed score request
is delivered only to the corresponding candidate's validation path. Bundles
still compare the sum of all edited-module scores, not each part independently.
The one-worker policy bounds retained import environments. Staging all
selected requests and replies retains their private source buffers and scratch
files until candidate validation; the existing preview limits bound the
candidate count, not total bytes. Grouping may score later parts of a bundle
whose earlier part fails. A simulated mixed regression reduced eight starts
to three while preserving all replies and report order; this is not a
measured full-project runtime or memory reduction.

The native mixed-request regression also compares the same five alias,
helper and bundle-part scoring requests in interleaved and grouped order,
using actual compiled Lean imports. All response fields and original source
bytes agree, and the scorer closes before candidate continuations resume.
In one local Lean 4.36.0 run, worker starts fell from four to two and scoring
wall time fell from 19.979 to 9.659 seconds. This is a fixture measurement,
not end-to-end GIR qualification or a timing requirement in CI.


### Preview-round baseline compilation reuse

After grouped scoring releases its worker, the candidate continuations
share one private temporary baseline artifact pool. It invokes the same
isolated module compiler and uses the replay cache's existing artifact
inventory and file-hash functions. Exact aliases, same-module helpers
and bundle parts request original module artifacts from this pool.
The key includes the module name and path, source digest, compiler
options and, for bundles, the digests of every preceding baseline
module's artifacts. Including the entire preceding overlay is
conservative: it can miss reuse between different but equivalent
dependency closures. The original checkout and base import search
environment are assumed fixed within a preview round; the pool rejects
a changed root or process environment, but does not rehash every
external imported object on each request.

Only a successful compilation with a complete observed artifact inventory
publishes an entry. Cached objects are hash-checked on reuse and copied,
not hardlinked, into each private baseline root. A partial build or
corrupted object cannot yield a baseline comparison. Candidate objects
and semantic checks remain isolated and are never cached by this pool.
The pool is destroyed at round exit, including failure; its records are
not persistent qualification receipts. Adoption still runs the ordinary
qualified replay and semantic comparison.

The native two-module regression requested seven baseline materializations,
including two identical dependency-ordered bundles and one changed
prerequisite. Four actual compilations sufficed, with three reuse hits.
Lean confirmed the expected definitions in the copied objects, including
the changed dependency case. A second regression tests failed compilation
cleanup and option changes. The grouped preview fixture also expects
reuse between an exact alias and a bundle host. This avoids redundant
preview compilation, not the downstream qualification requirement.


### Ranked qualification without speculative compilation

The ranked transaction regression uses real Git worktrees with controlled
replay observations. It covers first-choice success, fallback after a
nonzero candidate replay and a qualified score tie, cleanup of ignored
worktree state, exhaustion without adoption, malformed observation and
baseline failure rejection, and preservation of ranked rediscovery across
rounds. In the four-candidate first-choice-success fixture only one
candidate is attempted (one baseline and one candidate replay observation).
The three inferior candidates need no isolated preview builds or replay.
This is an avoided-work count, not a measured GIR runtime speedup.
The mixed preview regression also asserts that score-only reports preserve
candidate hashes, edit collections and scores without isolated compilation
or kernel comparison calls. Qualified replay and its semantic observation
remain mandatory before adoption; advisory-only previews retain the existing
baseline artifact pool. The chosen replacement is the first passing candidate
in estimated-score order, not a proven optimum in a different qualified
environment. Full production replay qualification remains outstanding.
