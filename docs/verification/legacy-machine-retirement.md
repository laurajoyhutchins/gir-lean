# Retirement of the hand-written machine implementation

The accepted direction is the typed counter and generic finite-machine compiler. This cleanup is based on canonical source commit `8a0d11aac99cee0dfb6eb7d565de9507c6f07ff5`, not on the old stacked deletion branch.

- Remove the complete `GIR/Complexity/Machine/` subtree (239 source files), including the manually refined execution paths and embedded historical fixtures.
- Remove four remaining modules outside that subtree which imported retired machine services: `BinomialResetBudget`, `UnusedHeaderBoundary`, `ScheduledBatchFraming`, and `BinomialWord`.
- Remove `GIRTests/RegisterDFSCore.lean` and 13 unregistered historical test modules. Preserve the registered mathematical and PolyT test suites; the two test imports into the removed machine subtree are retired.
- Preserve the public mathematical root, all 229 paths in the archived frozen-acceptance manifest, compiler/contract dependencies and the existing axiom allowlist. The six earlier integration blob differences are not changed by this cleanup.
- Reject manual machine modules through the repository dependency check and require maintained tests to be registered under `GIRTests`.

Source audit: the complete non-truncated canonical Git tree, the historical acceptance manifest, imports of the 201 non-machine/non-manifest local sources and the six previously changed acceptance sources were examined. The four non-machine legacy consumers were identified by named imports; historical tests were classified by registration under the current test root. This is a source-boundary audit, not a kernel certificate. Clean hosted qualification of the exact resulting tree is required before merge. Historical sources and receipts remain recoverable from Git history; no source history is rewritten.
