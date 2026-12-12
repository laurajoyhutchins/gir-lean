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

The report also emits `pruning-candidates.tsv`, combining source import reachability, declaration counts, direct consumers, registration in Lake and historical-manifest membership. The report distinguishes unregistered research from qualified declarations outside acceptance; neither is an automatic deletion instruction. The active contract scope comes from Lake's registered roots. Historical orientation and contract checks remain visible in the source inventory but are not treated as compiled statements until registered or imported by a maintained target.

The full independent replay now uses the same registered module scope as the acceptance report. Full-environment imports exposed a global test name collision between the dense traversal sentinel and the contract counter sentinel; dense traversal helper definitions are private. Failed report jobs retain explicitly labeled incomplete diagnostics, not qualification receipts.

The acceptance inspector preserves schema 3 and traverses the same transitive graph, including external dependencies. Module selection uses a hash set, output is emitted in bounded chunks, and root progress and elapsed times are logged separately on stderr. Full kernel replay precedes report export so a diagnostic-export bottleneck does not prevent collecting the independent replay evidence. A failed report still fails its qualification job.
