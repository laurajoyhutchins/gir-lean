# Qualification policy

- Every PR update and main push first runs a lightweight, fail-closed Git-tree
  classifier. Documentation, bibliography, site and presentation-only changes
  do not install Lean or repeat kernel replay. Manuscript edits with unchanged
  declaration-link sets use the blueprint checks; changed links require Lean.
- Lean source, build/dependency pins, vendor, kernel execution steps, proof
  tooling, evidence records and unknown paths require qualification. Routing-only
  changes run dedicated classifier tests; the existing kernel execution body
  is compared against the preceding revision. Missing or non-ancestor diff
  bases force qualification.
- Full qualification runs on proof-relevant main pushes and ready PRs targeting
  main. Manual dispatch, reusable qualification calls and the qualify-full
  label (including draft milestones) override scope filtering. Full and focused
  Lean jobs retain their existing commands and audits.
- Before merging a mathematical milestone, require a successful full run for
  the current candidate merge tree. A presentation-only revision may reuse
  the earlier proof evidence only when the mathematical inputs are unchanged;
  a skipped job is not a new qualification receipt. Branch protection must
  account for the scope decision rather than interpreting a skip as a replay.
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
