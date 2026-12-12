# Proof declaration conventions

Name public declarations for their mathematical statements, not for the tactic or proof history. Prefer subject-first names with relation suffixes: `_eq` for equality, `_equiv` for coefficient equivalence (`PolyEq`), `_iff` for logical equivalence, `_perm` for occurrence-preserving list permutations, `_congr` for congruence, and `_of_…` for essential hypotheses. State existence and uniqueness explicitly. Avoid vague suffixes such as `correct`, `exact`, or `flat` without an identified relation or target.

Keep generic finite enumeration, finite sums and polynomial operations in Foundations and Algebra; keep scheme-specific theorems in their milestone modules. Do not introduce compatibility declarations. Migrate callers atomically within each semantic refactor; qualify dependent branches against the new canonical interface before merging. Update blueprint links with canonical names. Avoid cross-milestone file moves except in a dedicated upstream PR.

Shared infrastructure changes target main independently of mathematical milestones. Integrate them upstream before dependent milestones. Preserve verified commits and replay combined candidates; do not force-push active proof branches. Milestone-specific tests, theorems and blueprint links belong to children of their milestone.

## CI quality ratchet

The source-quality job checks every PR and main push without installing Lean. New first-party tabs, trailing whitespace, single-line unscoped elaboration-limit increases and warning/implicit-setting bypasses are rejected. This is a lightweight textual guard, not a Lean parser. Use localized, documented exceptions through reviewed policy changes rather than suppressing warnings.

The existing clean and focused Lake builds check first-party warnings against `.github/ci/lean-warning-baseline.json` (GIR, GIRTests and the canonical research contract; vendor warnings are tracked separately). Warning identities include file and diagnostic text, plus the unused simp argument when available; counts distinguish occurrences without depending on line numbers. The baseline cannot expand relative to the PR base. A clean build reports retired allowances for removal; focused builds may omit unchanged modules, so they do not determine which allowances to retire. The initial baseline comes from the observed successful Lake build in run 48941081035. Clean replay and the separate transitive axiom check remain required independently.

After first-party warnings are eliminated, enable warnings-as-errors. Qualify mathlib's standard linters and explicit implicit-parameter settings separately against the pinned toolchain before making them mandatory. Require the source-quality job in branch rules; workflow changes alone do not activate protection.
