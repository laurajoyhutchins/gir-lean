# Qualification policy

- Every PR update automatically runs source/dependency checks and incremental
  qualification of changed Lean modules and affected semantic consumers.
  Documentation-only changes need not install Lean.
- Full qualification runs on main pushes, ready PRs targeting main, and PRs
  carrying the qualify-full label (including draft integration milestones).
  The label is a scheduling request, not proof of correctness.
- Before merging a milestone, require a successful full run for the current
  candidate merge commit. Configure main branch protection separately to require
  the full check; never treat a skipped run or an earlier SHA as qualification.
- Full qualification starts with a clean GIR build; it does not restore project
  artifacts. It retains the independent replay and transitive axiom audit.
  Successful main and trusted milestone push runs seed the same incremental cache family used by PRs.
- The shared setup verifies the pinned Lean release checksum even on a cache hit
  and requests only pinned Mathlib import roots. Lake rehashes project sources
  on incremental builds; cache artifacts are not final proof certificates.
- Scope selection follows Lean import dependencies; unchanged import-only
  aggregators are traversed without being independently selected. Broad
  configuration/CI changes select full library targets.
- Do not propagate the CI changes to retired branches. Merge the CI PR first,
  then integrate it into maintained milestone bases and active descendants.
- Record workflow run, tested merge SHA, cache state, and failure stage. Distinguish
  proof failures, timeouts, provisioning failures and cancelled runs.
- Blueprint rendering remains independent. No external runner or cloud service
  is required. The 30-second warm-check objective is a measurement target,
  not a proof timeout.

The qualify-full label and required branch checks must be configured by a
repository administrator if not already available.

Incremental jobs may also restore .lake/packages using a key bound to the lockfile,
platform, toolchain and Mathlib root set. Restored tracked worktrees are checked
against the manifest before use; scoped Mathlib retrieval still runs. Full
qualification never restores this cache, and successful main builds seed it.
Compare restore and save overhead against the cold clone cost before retaining
this optimization. Cache hits do not replace the clean qualification boundary.
