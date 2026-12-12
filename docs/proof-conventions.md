# Proof declaration conventions

Name public declarations for their mathematical statements, not for the tactic or proof history. Prefer subject-first names with relation suffixes: `_eq` for equality, `_equiv` for coefficient equivalence (`PolyEq`), `_iff` for logical equivalence, `_perm` for occurrence-preserving list permutations, `_congr` for congruence, and `_of_…` for essential hypotheses. State existence and uniqueness explicitly. Avoid vague suffixes such as `correct`, `exact`, or `flat` without an identified relation or target.

Keep generic finite enumeration, finite sums and polynomial operations in Foundations and Algebra; keep scheme-specific theorems in their milestone modules. Do not introduce compatibility declarations. Migrate callers atomically within each semantic refactor; qualify dependent branches against the new canonical interface before merging. Update blueprint links with canonical names. Avoid cross-milestone file moves except in a dedicated upstream PR.

Shared infrastructure changes target main independently of mathematical milestones. Integrate them upstream before dependent milestones. Preserve verified commits and replay combined candidates; do not force-push active proof branches. Milestone-specific tests, theorems and blueprint links belong to children of their milestone.

## CI quality policy

GIR, GIRTests, and the canonical research contract compile with Lean's
`warningAsError` option enabled. Independent source replay uses the
same option. Vendored sources retain their pinned compilation options.
There is no warning allowance or diagnostic baseline.

The source-quality job checks every PR and main push without installing
Lean. It rejects new first-party tabs, trailing whitespace, single-line
unscoped elaboration limits and warning/implicit-setting bypasses.
This is a lightweight textual guard, not a Lean parser. Fix warnings at
their source rather than disabling linters.

Qualify further mathlib linters and explicit implicit-parameter settings
separately against the pinned toolchain. Require the source-quality and
applicable mathematical checks in branch rules; workflow changes alone
do not activate protection.
