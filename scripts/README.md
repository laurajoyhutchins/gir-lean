# GIR verification tooling

Use `python3 scripts/verify.py static` to check source provenance, mathematical import boundaries, and the Python regression tests without Lean. With the pinned Lean/Lake environment prepared, `python3 scripts/verify.py replay` performs fresh source replay and executable fixtures, without importing cached local proof objects.

CI uses the same entry point for scope classification, focused target selection, Mathlib roots, and dependency cache validation. The shell wrapper and original Python filenames are compatibility entry points; implementations live in `girtools/`.

`python3 scripts/inspect_proof.py modules` exports the logical source inventory; `dependencies` exports the complete local import graph; `progress` reads the evidence ledger; `timings <log>` reads measured Lake timings. Closure exports use the existing Lean auditors. Inspection does not grant qualification.

The standalone offline bundle format and historical evidence files are preserved. Its independent source-resolution and object-integrity requirements are intentionally not replaced by the hosted graph parser in this migration.

For a local full qualification with an already prepared pinned environment, run `python3 scripts/verify.py full --log-dir <directory>`. For explicit focused targets, use `python3 scripts/verify.py focused --targets-file <file> --log-dir <directory>` (one Lake target per line). The hosted workflows retain separate build, blueprint, and replay steps for timing and evidence. The offline profiles now target current compiler modules, and portable replay runs the extracted executable fixtures too.
