# GIR verification tooling

Use `python3 scripts/verify.py static` to check source provenance, mathematical import boundaries, and the Python regression tests without Lean. With the pinned Lean/Lake environment prepared, `python3 scripts/verify.py replay` performs fresh source replay and executable fixtures, without importing cached local proof objects.

**Use `python3 scripts/verify.py incremental` for normal proof development.** It runs the stock-kernel replay only for missing content-addressed evidence, then checks all fixtures, axioms and blueprint links. CI uses the same implementation; exact qualified merge trees inherit their successful receipts on main. See [incremental verification](../docs/incremental-verification.md). Implementations live in `girtools/`. The standalone compatibility entry points have been retired.

`python3 scripts/inspect_proof.py modules` exports the logical source inventory; `dependencies` exports the complete local import graph; `progress` reads the evidence ledger; `timings <log>` reads measured Lake timings. Closure exports, axiom checks and statement inventories use the single `girtools/lean/Inspect.lean` template. Inspection does not grant qualification.

The standalone offline bundle format and historical evidence files are preserved. Its independent source-resolution and object-integrity requirements are intentionally not replaced by the hosted graph parser in this migration.

For a local full qualification with an already prepared pinned environment, run `python3 scripts/verify.py full --log-dir <directory>`. For explicit focused targets, use `python3 scripts/verify.py focused --targets-file <file> --log-dir <directory>` (one Lake target per line). The ordinary hosted path no longer duplicates Lake compilation and source replay. Full qualification remains the independent build and fresh-replay release path. The offline profiles now target current compiler modules, and portable replay runs the extracted executable fixtures too.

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

## Operational configuration

The repository-root `gir.toml` is the source of operational defaults (Python 3.11+). Edit it for replay concurrency, history retention, artifact retention/compression, qualification job timeouts, hosted runner selection, subprocess timeouts and download retries. Validate with `PYTHONPATH=scripts python3 -m girtools.config` or query individual values using `--get SECTION KEY`. The existing scope job exports validated values to the kernel, incremental and promotion jobs; the independent snapshot job reads artifact settings after checkout. Bootstrap scope, final gate and independent auxiliary workflow scheduling remain fixed so configuration can be read without adding scheduling jobs. `GIR_REPLAY_JOBS` overrides the default CPU-capped worker count; `--history-limit` overrides the replay-mode default. Unknown/missing keys and invalid values fail closed. No config option changes the required qualification, axioms, receipts, dependency provenance or mathematical schedule. The reviewed operational-only settings do not participate in replay identity or require kernel qualification when both the old and new configuration validate. Runner selection and any future unreviewed fields are identity-bearing and changes require full qualification. Configuration parser, verifier, acceptance policy, dependency locks and workflows remain qualification inputs. GitHub cache discovery and per-module replay keys use the same canonical compatibility projection; actual platform and Lean version remain bound separately.

## Pinned Lean installation

`lean-toolchain` selects the exact stable release. `lean-release-lock.toml` stores the independently reviewed SHA-256 for each supported release/platform; currently only Linux X64 is locked. `girtools.toolchain` derives the official release URL, archive filename and extracted directory. CI verifies the checksum on downloads and cache hits before extraction, then checks the installed version. The lock participates in dependency and qualification identity. To upgrade, update `lean-toolchain`, add the independently verified checksum to the lock, update Lake dependencies as required and run full qualification. Missing pins and unsupported platforms fail closed.

## Cache and receipt metadata

`girtools.metadata` defines stable semantic cache namespaces, explicit format schemas, canonical SHA-256 compatibility fingerprints and qualification/replay artifact names. Hosted lookup keys are derived once in the scope job from the configuration projection, source and execution input digests, and platform; restore prefixes share that derivation. A run attempt suffix distinguishes artifact instances, not schema versions. Module receipts now carry an explicit schema; unversioned or unknown-schema module receipts are cache misses and are regenerated only after successful verification. Hosted qualification receipts retain their existing schema and exact tree/run/job validation. Previous cache namespaces are not used as fallback; old hosted receipts remain historical evidence and are never rewritten or relabeled as newly verified.

## Adaptive replay resources

`replay.jobs` is a configurable worker ceiling (default 256, not a request to start 256 processes). Replay detects CPU affinity, visible cgroup v2 CPU quota, host available memory and cgroup v2 remaining memory. `replay.memory_per_worker_mib` is the cold-start memory estimate and `replay.memory_reserve_mib` reserves host headroom. The scheduler admits ready modules by critical-path priority and estimated peak RSS budget; a single oversized module is still attempted instead of skipped. `GIR_REPLAY_JOBS` explicitly overrides the CPU-derived ceiling, not the memory admission policy. On hosts without memory detection, automatic mode uses one worker. Estimates are advisory, not hard RSS limits. Linux GNU time supplies observed child peak RSS when available; verified replay writes a separate advisory `replay-costs.json` inside the writable cache, never into module receipts. Later runs prefer measured replay times over Lake estimates and use previous RSS with 25% headroom. Missing/corrupt telemetry is ignored, no proof checks are bypassed, and a failed proof is never retried as a success. Resource settings remain operational-only and do not invalidate proof evidence.
