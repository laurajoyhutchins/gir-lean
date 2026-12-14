# Lean verification

An independent Python package for incremental, receipt-backed Lean qualification.
The runtime has no third-party Python dependencies. The current backend targets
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
