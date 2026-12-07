# Proof declaration conventions

Name public declarations for their mathematical statements, not for the tactic or proof history. Prefer subject-first names with relation suffixes: `_eq` for equality, `_equiv` for coefficient equivalence (`PolyEq`), `_iff` for logical equivalence, `_perm` for occurrence-preserving list permutations, `_congr` for congruence, and `_of_…` for essential hypotheses. State existence and uniqueness explicitly. Avoid vague suffixes such as `correct`, `exact`, or `flat` without an identified relation or target.

Keep generic finite enumeration, finite sums and polynomial operations in Foundations and Algebra; keep scheme-specific theorems in their milestone modules. When dependent PRs are active, introduce canonical semantic names while preserving old theorem types through compatibility declarations; migrate callers and remove aliases only after downstream qualification. Update blueprint links with canonical names. Avoid cross-milestone file moves except in a dedicated upstream PR.

Shared infrastructure changes target main independently of mathematical milestones. Integrate them upstream before dependent milestones. Preserve verified commits and replay combined candidates; do not force-push active proof branches. Milestone-specific tests, theorems and blueprint links belong to children of their milestone.
