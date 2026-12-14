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

### Certificate serialization

The engine emits canonical `schema`, `kind`, `subject`, `evidence`
envelopes. Module, auxiliary and external-preparation receipts validate their
exact content identities and payload hashes. Old schemas are cache misses,
not accepted by a compatibility reader. A generic verification report
includes the existing checked qualification graph in
`evidence.verification.certificate_graph`. Project adapters can emit their
own informational report kinds using the same codec; these do not authorize
cache reuse or hosted promotion.
