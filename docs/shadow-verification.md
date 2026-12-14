# Incremental verification in GIR

The standard qualification workflow now restores Lake build artifacts from the
dedicated qualified-main cache namespace before the standalone Lake build.
The cache is keyed by platform, pinned dependencies, verification tooling,
vendor sources and first-party Lean sources. Prefix restore lets Lake reuse
unchanged artifacts across proof edits. The existing build uses `lake --rehash`;
the independent fresh replay still excludes the entire local build directory,
and fixtures, axiom checks and other gates remain mandatory.

Only successful full qualification on main publishes entries in this namespace.
Focused jobs can restore the same baseline after trying their existing focused
cache. An exact cache hit does not trigger another upload. This is an
optimization of build work, not a receipt authorizing skipped kernel checks.
The first successful main run seeds the namespace; actual cache hits and runtime
savings require hosted qualification.

## Change impact

From a clean committed checkout:

```sh
python3 scripts/verification_impact.py --base HEAD^1
python3 scripts/verification_impact.py --base main
```

This uses GIR's existing qualification inventory, import graph and change
policy, without a Lean toolchain or external database. It reports direct changes,
the full affected module cone, reasons for inclusion and the unchanged module
count. Unknown or unavailable inputs conservatively affect the entire catalog.
Documentation-only changes follow the existing presentation policy.
The kernel workflow publishes the same summary in its existing scope job.

The report describes a source dependency cone, not authenticated historical
receipts or elapsed time saved. It does not change routing or skip any checks.
The separate research prototype for field-sensitive kernel receipts remains
experimental; no additional installer or signing key is required for this
workflow.
