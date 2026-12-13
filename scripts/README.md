# GIR verification tooling

Use `python3 scripts/verify.py static` to check source provenance, mathematical import boundaries, and the Python regression tests without Lean. With the pinned Lean/Lake environment prepared, `python3 scripts/verify.py replay` performs fresh source replay and executable fixtures, without importing cached local proof objects.

CI uses the same entry point for scope classification, focused target selection, Mathlib roots, and dependency cache validation. Implementations live in `girtools/`. The standalone compatibility entry points have been retired.

`python3 scripts/inspect_proof.py modules` exports the logical source inventory; `dependencies` exports the complete local import graph; `progress` reads the evidence ledger; `timings <log>` reads measured Lake timings. Closure exports, axiom checks and statement inventories use the single `girtools/lean/Inspect.lean` template. Inspection does not grant qualification.

The standalone offline bundle format and historical evidence files are preserved. Its independent source-resolution and object-integrity requirements are intentionally not replaced by the hosted graph parser in this migration.

For a local full qualification with an already prepared pinned environment, run `python3 scripts/verify.py full --log-dir <directory>`. For explicit focused targets, use `python3 scripts/verify.py focused --targets-file <file> --log-dir <directory>` (one Lake target per line). The hosted workflows retain separate build, blueprint, and replay steps for timing and evidence. The offline profiles now target current compiler modules, and portable replay runs the extracted executable fixtures too.

Use `python3 scripts/inspect_proof.py axioms` or `statements` after building the corresponding modules. `python3 scripts/verify.py inspector-test` runs the imported-environment regression, including unauthorized-axiom rejection. Historical evidence documents may refer to retired script paths at their original commits.

After building the complete package, export the schema-3 acceptance inventory and its validated summary:

```sh
python3 scripts/verify.py build
python3 scripts/inspect_proof.py acceptance-closure > acceptance-closure.tsv
python3 scripts/inspect_proof.py acceptance-summary acceptance-closure.tsv --out acceptance-audit
python3 scripts/inspect_proof.py statements > statement-inventory.jsonl
```

Schema 3 records the full loaded repository catalog, tagged roots, local nodes, edges touching repository declarations, and transitive axiom summaries. Reachability traverses external packages as well; it is not a deletion oracle. The statement JSONL header identifies the Git revision and dirty state. The canonical acceptance names are stored together in `girtools/inspection.py` and must be updated deliberately on theorem renames.

The two reports can also be generated together with `python3 scripts/verify.py reports --out /tmp/gir-declaration-reports`. CI runs this on changes to the inspector or its validation tests (and explicitly forced qualification), in either the focused or full job. Ordinary mathematical edits do not trigger a full declaration export.

The report also emits `pruning-candidates.tsv`, combining source import reachability, declaration counts, direct consumers, registration in Lake and historical-manifest membership. The report distinguishes unregistered research from qualified declarations outside acceptance; neither is an automatic deletion instruction. The canonical contract and its tests now reside under GIR and GIRTests; they qualify through the maintained roots. The historical separate contract-library scope is retained only for the project inventory's compatibility regression.

The full independent replay now uses the same registered module scope as the acceptance report. Full-environment imports exposed a global test name collision between the dense traversal sentinel and the contract counter sentinel; dense traversal helper definitions are private. Failed report jobs retain explicitly labeled incomplete diagnostics, not qualification receipts.

The acceptance inspector preserves schema 3 and traverses the same transitive graph, including external dependencies. Module selection uses a hash set, output is emitted in bounded chunks, and root progress and elapsed times are logged separately on stderr. Full kernel replay precedes report export so a diagnostic-export bottleneck does not prevent collecting the independent replay evidence. A failed report still fails its qualification job.

## Qualification policy

Routine proof changes use incremental hosted qualification, whether a pull
request is draft or ready for review. The scope classifier selects:

| Mode | Changes | Required checks |
| --- | --- | --- |
| Static | Presentation, independent experiments, unchanged manuscript links | Existing static and presentation gates |
| Focused | Internal mathematical proofs, module moves/consolidation, test changes, implementation and ordinary compiler refactors, changed manuscript links | Dependency and source gates, Lake rehash build of affected reverse-import closure and both public roots, axiom audit including the final theorem, blueprint declaration resolution, affected execution fixtures |
| Full | Acceptance/specification, foundational or CNF definitions, selected machine-model/lowering and asymptotic trust boundaries, final theorem, toolchain/lockfile/vendor, verification code, unknown paths, explicit qualify-full label or dispatch | Standalone build, independent clean source replay, complete fixtures and axiom audit, declaration reports |
| Reused | Main merge commit matching a successful PR receipt | Scope checks and exact-tree evidence validation; no new replay claimed |

An additive change to the literal historical retirement map in
`girtools/boundaries.py` is focused only when its old entries and all other
Python syntax are unchanged and both retired and replacement source paths
are in the diff. The boundary validator still enforces actual retirement
and public-closure membership. Other verification-tool changes require full
qualification. The protected path list is conservative at file granularity;
an exceptional research milestone or suspected semantic change should use
`qualify-full` even if the path classifier selects focused.

The focused build uses Lake's source/dependency rehash and cached build
artifacts. It is not a fresh isolated replay of every module. Full replay
remains a distinct, stronger qualification and is required before claiming
a new complete research milestone or promoting a ledger obligation to
QUALIFIED/ADMITTED.

After a successful PR proof job, CI publishes a small JSON receipt containing
the checked Git tree, merge parents, run ID, attempt and qualification mode.
On a push to main, reuse is allowed only for an ordinary two-parent merge
whose first parent is the previous main revision and whose exact tree and
second parent match a successful receipt. The Actions run and actual kernel
job must have succeeded; a skipped job, weaker scope, stale attempt, changed
tree/base, expired artifact, or inaccessible API cannot authorize reuse.
Absent evidence, including squash/rebase merges and direct pushes, triggers
full qualification for non-static changes. Do not bypass this gate with a
green scope-only run. The receipt records the entire Git tree, including
toolchain and lockfile; Lake's dependency rehash handles incremental objects
within the focused check. No historical receipt is rewritten.

Use `python3 scripts/test_qualification_scope.py` and
`python3 scripts/test_focused_targets.py` to exercise routing and receipt
validation without Lean.
