# Incremental kernel qualification

Ordinary proof PRs now execute a single content-addressed stock Lean replay.
The replay catalog is the existing complete qualification inventory, not a
selection of guessed final declarations. Each key binds the module source,
options, import order, transitively keyed local prerequisites, pinned
toolchain/lock context and verification tooling. A Lean-proved planner selects
exactly missing keys. Previously qualified object files, including split
module objects and executable IR, are restored into a fresh output directory
after digest validation. Only misses run Lean. Every module is accounted for;
all executable fixtures, transitive axiom audits and blueprint links still run.
There is no separate local Lake compilation on the ordinary path. Lake
prepares pinned external prerequisites only.

With the pinned environment prepared (local tracked edits are supported; stage newly added files; hosted qualification requires a clean commit):
```sh
python3 scripts/verify.py incremental
python3 scripts/verify.py incremental --fresh
python3 scripts/verify.py full
```

The default local cache is .lake/gir-replay-cache. The fresh switch ignores
receipts and requalifies the complete replay; full uses the same pipeline
with fresh evidence policy and the additional standalone Lake package check. Acceptance-critical changes,
tooling/lock changes, explicit qualify-full, and manual full qualification
still take the full path. Direct pushes or merges without exact successful
PR evidence take full qualification. A successful same-repository PR
qualification can be reused for its identical main merge tree, with base,
head, mode, run attempt and kernel job status checked against GitHub. The
main workflow promotes the checked replay artifact bank from that exact run.
If promotion is unavailable, later runs rebuild their cache misses.

The cache is trusted local/hosted evidence, not a defense against malicious
Lean programs, compromised runners, or forged object/receipt pairs. The
pinned external package cache and the existing import parser remain trusted;
the planner's theorem is about missing exact evidence keys, not arbitrary
Lean kernel semantics or cryptographic collision resistance. No native
field-sensitive receipt or unchecked kernel insertion is used. Hosted banks retain the current qualified snapshot. Local banks retain up to 1024 historical entries by default; use `--history-limit` to set the number. The workflow summary
reports actual fresh and reused module counts, not predicted savings.
The real-kernel cache regression exercises cold/warm replay, transitive
invalidation, corruption, failed proof nonpublication and split IR artifacts.

## Parallel proof development

Use a shared writable bank sequentially across worktrees, or separate writable
banks per worker and combine them at integration time:

```sh
python3 scripts/verify.py incremental --cache /tmp/merged-evidence \
  --evidence-from /tmp/branch-a-evidence \
  --evidence-from /tmp/branch-b-evidence
```

Additional banks are read-only trusted evidence sources. Every selected entry is
validated against its exact current module key and artifact hashes. Only after
successful qualification are selected entries copied into the writable bank.
The Lean theorem `plan_append` shows that combining banks removes exactly the
obligations removed by applying them in sequence. History retention supports
reverts and alternative proof attempts without recomputing old checked keys.
Do not share a writable directory between concurrent verifier processes.

Stacked PRs recover a matching parent artifact bank from a completed successful
same-repository qualification run, checking exact parent tree, head, attempt,
workflow and kernel job. A missing, expired or mismatching bank is a cache
miss, never grounds for skipping verification. Fork-produced evidence is
not promoted. Changes to verification tooling invalidate the previous context;
the first run after this upgrade will reseed its evidence.

## Required verification result

The single `GIR kernel qualification` workflow selects exactly one route.
Its always-running `GIR verification` job accepts only a successful scope
and the selected successful kernel job (or the deliberate static/reused
route with both kernel jobs skipped). Missing, failed, or cancelled required
work fails the gate. Require this check on main in GitHub branch rules.
All authority-bearing certificates use one schema (currently 3) and the single unified workflow.
The qualification receipt artifact is always named `gir-qualification`.
The schema, run ID and attempt are JSON metadata, never name suffixes.
The emitter supplies the canonical name to CI; a rerun replaces the receipt
within its workflow run. Discovery rejects a receipt from an earlier attempt
even if it has the canonical name. The replay bank remains scoped to the
validated attempt, so a receipt cannot select a bank from a different rerun.
Both the selected kernel job and the final verification gate must succeed.
The rollout fully qualifies the migration tree and issues a fresh schema-3
receipt and evidence bank. Earlier schema-1 and schema-2 artifacts remain immutable
historical records, not live qualification authority. Outstanding branches
must qualify once under the new workflow; obsolete receipts are not
converted by relabeling them or accepted through compatibility code. Both replay modes export the prepared-counter complexity
profile from the qualified environment. The branch rule itself must be
configured separately by a repository administrator.

## Continuous local verification

Prepare the pinned Lean environment and dependencies, then run:

```sh
python3 scripts/verify.py watch
python3 scripts/verify.py status
python3 scripts/verify.py explain
python3 scripts/verify.py watch --once
python3 scripts/verify.py watch --once --retry
```

The foreground watcher captures the exact tracked source bytes (stage new
files first), checks a stable double capture, and qualifies them in a private
detached Git worktree under `.lake/gir-live`. The original checkout and its
index are never edited. Dirty snapshots receive a local synthetic commit for
the existing clean-revision complexity probe; status records both original
HEAD and snapshot commit. The snapshot has a private copy of pinned Lake
packages, reused until the manifest changes. This costs disk space on the
first run but avoids concurrent Lake writes to another working session.

The same existing incremental verifier checks all module obligations, fixtures,
axioms and blueprint links and emits the prepared-counter complexity profile.
A dedicated writable evidence bank can reuse the normal local bank read-only.
A process lock prevents concurrent writers within one working tree. No hosted
receipt is issued and protected-branch full-qualification policy is unchanged.

An unchanged qualified or failed snapshot does not rerun verification.
Use `--retry` to retry the initial snapshot. A source edit during a check
does not mutate the private snapshot; that result may be retained but
`status` reports the new source as pending. `--once` exits nonzero if the
current source is not qualified. Status and profile paths are recorded in
`.lake/gir-live/status.json`; `explain` lists changes from the last successful
snapshot, not a declaration-level invalidation proof. The first implementation
polls tracked bytes once per second and runs one verification at a time.
It does not yet cache each auxiliary audit independently or preempt long jobs.
Restart the watcher after changing its own implementation.

Changes to the continuous verifier also trigger a real-Lean smoke check after
full replay in CI: the private worktree must qualify using the already checked
bank with zero fresh modules, and an unchanged second invocation must leave
the status record untouched. This tests integration without a second full
source replay.

## Incremental auxiliary obligations

Executable fixtures, transitive axiom audit, and blueprint links have separate
receipts in the common content-addressed replay bank. Keys bind ordered driver
roots, transitively reachable local module keys, hashes of actual checked
objects (including split objects and executable IR), and the Python runtime.
The existing module context binds the pinned external lock, Lean version,
verification tooling and non-module execution inputs. The schema is metadata.
The combined fixture driver is unchanged. The axiom audit conservatively
uses the entire catalog; blueprint resolution uses the GIR closure.
Cached fixture and audit outputs are revalidated against the axiom allowlist.
Missing, corrupt or mismatched evidence executes the original check. Fresh
and independent full verification never reuse auxiliary receipts. Publish
only after mandatory checks and any requested complexity extraction succeed.
Read-only banks and bounded history work as for module evidence. Cached timing
output is historical evidence, not a new performance measurement. The trust
model is unchanged; this is not authentication against a compromised runner.
Static tests and external dependency checks remain mandatory.

## Receipt-backed preflight

Static source validation and each synthetic tooling/inspector test share the
same obligation bank as replay. Tooling keys cover all scripts, pinned
configuration, Python/Lean/Git identities, relevant environment and Git
configuration. Source-policy keys additionally bind the actual Lean source
inventory, vendor provenance, and frozen acceptance manifest. A mathematical
edit invalidates source-policy evidence but not independent synthetic tests.
Explicit static/inspector commands still run independently; full hosted
qualification uses the same fresh pipeline to seed all receipts in one pass.

External dependencies use per-package qualification receipts bound to the
lockfile entry and observed repository identity, current Git commit and
tracked cleanliness. Git observations are always freshly obtained before
reuse and rechecked before publication. We do not skip Git integrity probes
or Lake's prerequisite build on the strength of a lockfile or receipt alone.
This caches the validation decision, not the mutable filesystem itself.
Changing the pinned dependency, dirtying its sources, or redirecting its
checkout invalidates evidence or fails qualification. The cost of the live
probes remains; no external preparation speedup is claimed. All receipts
are published through one bank only after the qualification succeeds.

## Incremental external preparation and integration qualification

A successful external preparation records coverage of the requested roots in
`.lake/packages/.gir-preparation.json`. It travels with the private dependency
copy and hosted package cache. The preparation context includes pinned
manifests, build configuration, dependency observations, platform, tool
versions and relevant environment. It also records the actual generated
package build inventory and SHA-256 content hashes. Unchanged local file
identities memoize hashing; copied/restored objects are rehashed. This uses
the existing trusted local filesystem and runner model, not adversarial
artifact attestation. Warm replay performs no Lake prerequisite build;
new roots extend a still-valid coverage set. Missing or changed artifacts,
changed context, and malformed receipts fall back to fresh preparation.
Independent full replay explicitly re-prepares all roots. Git source integrity
remains checked, and the artifact inventory is checked again before evidence
publication. Exact hosted dependency cache hits skip the redundant Mathlib
cache fetch; misses still use the existing scoped cache downloader and Lake.

Draft pull requests run the fast routing and regression checks but defer the
expensive kernel jobs. Their required GIR verification check deliberately
fails, and draft status independently prevents merging. Marking the consolidated
PR ready for review runs full qualification of the exact integration tree.
No draft receipt can authorize a merge or main promotion. Ordinary non-draft
changes retain their existing routing policy.

### External environment identity and warm-path checks

The preparation inventory also supplies a content identity for loadable
package objects and their ordered search paths. A module directly importing
an external package binds that identity; local transitive consumers inherit
it through the existing module-key construction. Modules importing only
Lean core do not gain a new package dependency. A changed external library
inventory conservatively invalidates all external consumers, even when the
changed artifact is unrelated to some of them; finer external import closure
certificates are not assumed. Replay rejects unregistered Lean search paths.
Trace metadata and local stat identities are not part of the portable object
identity. The warm path inventories packages once before and once after
qualification, reusing unchanged content hashes; fresh preparation hashes
only after the prerequisite build. The final observation also validates the
pinned Git state, eliminating redundant validation subprocesses. Complexity
profiles are emitted only after successful evidence publication.

### Module-scoped external identities

External preparation still checks the package inventory as a whole; proof
invalidation is narrower. The Lean 4.36 ExternalImports driver reads the
compiled .olean import header using Lean.findOLean and Lean.readModuleData.
All import flags are conservatively included. The pinned Lean writer uses
the same EnvironmentHeader imports for exported/private/server and IR data.
Header evidence is cached against the main object digest, provider and driver.
Resolution follows Lean's first-prefix search rule and checks newly inspected
providers against Lean itself. Each external module key binds the provider,
all split artifacts and IR, and recursive keys of its imports. Shared native
or unclassified build artifacts, toolchain and package lock changes invalidate
broadly. Core modules remain part of the pinned toolchain context and package
paths shadowing the core are rejected. Missing, unsupported or inconsistent
import evidence falls back to the whole-environment identity; it never
authorizes selective reuse. The complexity profile reports which mode was
used and the external root keys. New unrelated compiled modules do not
invalidate existing closures unless shared inputs change.

The draft tests exercise selective invalidation, adding roots, IR and shared
artifacts, prefix resolution, and fallback. The final qualification also runs
a real Lean three-module fixture and requires module-closure mode on GIR.

### Acceptance measurements and live evidence integrity

The draft integration job uses the pinned Lean release without Mathlib setup
or GIR replay. It exercises compiled-header inspection, actual kernel replay
cache behavior and composed evidence. It cannot issue a qualification receipt.
The final full run remains a separate mandatory gate.

Live status checks the saved complexity report digest and the private
prepared external environment before reporting qualification. The watcher
probes retained evidence every 30 seconds even without source changes;
explicit status and one-shot verification check it immediately. Missing or
changed evidence requires requalification. External package state is that of
the isolated private workspace, not the original checkout's mutable packages.
Use repeated `watch --evidence-from PATH` arguments to compose read-only
banks from trusted worktrees, with a single private writable bank per watcher.
No shared mutable writer or automatic trust of arbitrary worktree caches.

Complexity reports now separate empirical verification wall-clock seconds
from mathematical resource bounds: preflight, external preparation, plan,
module replay, auxiliary checks, complexity query, and final validation and
publication. These measurements cover the replay process, not toolchain
installation or the watcher's snapshot construction. Final qualification
must exercise cold, warm, and selective invalidation scenarios before any
performance claim is made.

### Common evidence storage

Module objects and non-module successful check outputs use one receipt format
and one content-addressed bank. Every entry records schema metadata, key,
kind, logical name and the exact payload file digests. Module receipts carry
Lean's compiled artifacts; auxiliary receipts carry UTF-8 output. Lookup,
validation, promotion from read-only banks and bounded history use the same
implementation. The complete active set is retained before pruning once.
There is no legacy receipt reader: old entry formats cannot qualify a hit
and are replaced through fresh qualification. Hosted merge authorization
remains separate, as does the external preparation inventory attached to the
actual package tree. Both still enforce their existing checks.

### Shared input manifest and preparation record

One input manifest captures the actual source inventory, registered Git paths,
verification tooling and runtime before receipt-backed replay. Static checks
and module keys use projections of that manifest, so proof edits still do
not invalidate independent tooling tests. The project parser checks each
source read against its captured digest. After all checks and complexity
extraction, an independent manifest recapture must match before evidence is
published. This reduces repeated scans without assuming a changing worktree
is an immutable filesystem; the live verifier still uses its private snapshot.

The external preparation inventory stays next to the actual package tree
for portable package-cache reuse, but uses the same receipt fields, payload
hash validation and atomic JSON publication as the evidence store. It does
not duplicate compiled dependency artifacts into the module bank. Old
preparation records are cache misses and are reissued, not retained via a
second reader. The hosted qualification authorization remains independent.

### One qualification pipeline

`verify.py incremental`, `verify.py incremental --fresh`, and
`verify.py full` now execute the same mandatory source-policy, static,
external preparation, module replay, fixture, axiom and blueprint checks.
Full forces fresh evidence and additionally verifies standalone Lake package
assembly and its log. It does not invoke a second replay implementation.
The explicit `replay` command is fresh source qualification, using the same
pipeline (without package assembly); all modes issue the common receipts.
Fresh runs reject read-only input banks and assert no module or auxiliary
success receipt was reused. Full CI calls the same command as local full
qualification. Hosted authorization still requires the exact qualified tree.
The phase report distinguishes package acceptance from kernel replay.

### Common dependency-ordered qualification trace

The existing Lean planner now checks an ordered trace spanning input checks,
package acceptance (full only), external preparation and resolved external
roots, local kernel modules, fixtures, axiom audit and blueprint checks.
Module nodes depend on their local imports and resolved external roots;
object-based auxiliary checks depend on their declared roots. The external
closure inspector remains responsible for the dependency keys underlying
external root identities. The trace records completed phase outcomes in
prerequisite order, without introducing a second execution scheduler.

The kernel-checked `checkOrder_correct`, `ordered_sound` and
`qualification_sound` theorems establish ordering and conditional soundness
of exact-key reuse plus fresh checks. The existing minimum missing-set theorem
continues to apply to all keys in the trace. The production verifier checks
this complete trace before publication with a single Lean planner invocation.
This is a certificate of dependency ordering and coverage, conditional on
complete input identity, sound evidence, and sound individual checkers; it
is not a proof of the Python implementation, filesystem or hash function.

### Warm-path receipt reuse

Local auxiliary receipt hits no longer rewrite their payload or metadata.
The exact UTF-8 bytes used by the caller are read and hashed once, rather
than hashing the file and then reading and hashing it again. A valid hit in
another read-only bank is still promoted into the writable bank; corrupt
or missing evidence still requires a fresh check. Retention timestamps are
updated without rewriting content. Module artifact hashes remain checked
against the receipt and again against restored bytes; auxiliary identities
continue to bind the actual objects in the checked replay directory.
The small real-Lean fixture prints per-scenario plan, replay, audit and
publication times. These are smoke-test measurements, not GIR-scale
performance estimates.

### Reuse of checked complexity queries

The prepared-counter resource query is now an object-dependent obligation.
Warm verification reuses its exact parsed numerical output when the checked
module closure and probe context match. The report is reconstructed for the
current revision and current verification counts; old revision-bearing
reports are not reused. Fresh qualification bypasses the receipt, and a
changed object invalidates it. This also includes the query in the common
qualification trace. The existing clean-revision checks and strict parser
remain mandatory.

### Reuse outside GIR

The project-independent entry point is `python3 /path/to/scripts/verify_lean.py
--root /path/to/project incremental` (or `full`). The checkout must use
Git, a pinned Lean toolchain and a tracked Lake manifest. A tracked
`lean-verification.json` selects source roots, module globs, allowed
elaboration options and Lake build targets. For example:

```json
{"libraries": [{"source_dir": ".", "globs": ["Example.lean", "Example/**/*.lean"]}], "targets": ["Example"]}
```

Generic verification binds every tracked non-module input and the installed
verifier's own source identity; it does not inherit GIR presentation-file
exemptions. It rejects omitted Lean files, unsupported module names/options,
ambiguous source layouts, unpinned package dependencies, admissions and
nonstandard axioms. All visible declarations in the selected modules are
subject to the common axiom audit. The GIR adapter supplies the existing
frozen vendor checks, static tests, executable fixtures, blueprint and
complexity report, without a separate replay implementation. Generic reports
contain actual replay counts and qualification coverage, not GIR resources.
The generic interface currently supports standard Lake module layouts and
pinned Git packages; arbitrary plugins, generated modules, local path
packages and advanced Lake options require an explicit supported extension.
The integration fixture checks an unrelated library cold, warm, after a
local edit, in fresh full mode, and with unauthorized axioms or missing scope.

### In-repository reusable package

The shared engine is now physically under `packages/lean-verification`,
with its own `pyproject.toml`, installable `lean_verification` Python
namespace, bundled Lean sources and `lean-verify` entry point. The generic
package does not import GIR code. GIR's repository entry point uses the
engine in its current checkout and supplies its policy through an adapter.
The generic integration test installs the package into an isolated target
directory, then qualifies a separate Lean repository using that installation.
Engine source hashes bind the loaded package in both installed and checkout
execution. CI cache keys and inspection triggers include the new location.
The live watcher and hosted qualification authorization still belong to the
GIR integration. The move invalidates old evidence and issues new evidence
through the normal qualification process.

### Canonical certificate envelope

All live qualification, module, auxiliary obligation and external preparation
records use the exact top-level fields `schema`, `kind`, `subject` and
`evidence`. A hosted qualification subject identifies the commit, base, head
and tree; evidence contains the mode, run ID and attempt. Content-addressed
subjects identify the key and logical name; evidence contains the exact file
hashes, with embedded data only for portable preparation receipts. The shared
`lean_verification.certificates` codec rejects duplicate JSON fields, non-JSON constants, obsolete schemas,
unknown fields and mismatched kinds. The existing workflow, exact-tree, job,
file-integrity and dependency checks remain mandatory; serialization alone
never establishes qualification. Old receipts are archival, not translated
into current authority. Reissue through fresh qualification at cutover.
Complexity inventories, profiles, review inputs and comparison outputs use
the same envelope with distinct informational kinds. They cannot satisfy
qualification or evidence-bank validators. Profiles attach the existing
Lean-checked qualification trace with typed nodes and exact prerequisite
keys, including the prepared and optional machine probe obligations.
Consumer edges are the reverse of the existing prerequisite edges; there
is no second dependency graph or scheduler. The graph records checked
module/obligation dependencies, not an additional proof of each declaration.
