# Disjoint counting sparsification

Status: principal theorems compiled and axiom reports accepted in the
#68 Lake build at df293006925cfd7a1fb434cbe66906ba51d4106a
(run 47935194151); the test module had a doc-comment syntax error
(corrected in c19aa5e17c77c0c4894b547d76e5d406d3b0c43b).
This independently consolidated #10 revision requires its own complete
kernel, blueprint and axiom qualification before merge.

## Exact public interface

- `GIR.Sparsification.scheduledSparseRun_exact`: actual auto-fueled
  deterministic counting on raw width-at-most-three CNF, preserving
  the declared ambient universe. Requires only M >= 2, width <= 3,
  0 < a, 2*a < b and 2 <= g. The proof consumes the merged #11
  `GIR.Counting.scheduledRun_exact` and native #7 occurrence theorems.
- `GIR.Sparsification.canonical_terminal_contract`: each canonical
  terminal has at most 4*M^2*n reduced variables, validGraph admission
  (degree at most three and clause width at most three), and the exact
  unused-variable multiplicity identity.
- `GIR.Sparsification.scheduledSparseRun_actual_visit_bound`: for
  positive rational sigma and the computable threshold chooseForSigma,
  the actual nonidle completed visits are bounded by
  (depthConstant(3,M)*n+1)^2 * 2^(sigma*n).
  The proof-only CompletedVisits relation uses the actual stepRun and
  early stopping test, not a different counting algorithm.

The pinned upstream disjoint branch partition, normalized count identity,
frontier mass invariant, width preservation and sharp visit bound are
consumed directly. This is the disjoint counting sparsifier, not the
ordinary overlapping decision sparsifier. Canonical serialization is
only syntax transport. Neither reference enumeration nor a new fallback
is invoked by the executable. Empty formula and zero-variable terminals
have explicit fixtures; duplicate and tautological syntax has a
theorem-level regression.

The vendored closure is retained byte-for-byte from the recovery work
in #8/#64/#66/#68. See NOTICE and vendor/SOURCES.json for attribution.
The native bit-cost work in GIR/Complexity is deliberately not included.
Computing stopping budgets and primitive transition costs, uniform
scheduling and the final machine-time result remain #8/#12 obligations.

## Acceptance gate

Review exact statements and hypotheses. Prove the named result on the
actual executable definitions, independently replay the pinned kernel,
record exact revision, commands and axiom dependencies. No placeholders,
unapproved axioms or weaker surrogates. Merge only after all primary
and secondary dependencies qualify. The standalone Lake build,
blueprint declaration audit, clean replay and full transitive axiom
audit must pass on this consolidated revision.

## Replay

```sh
python3 scripts/check_vendor.py
python3 scripts/check_dependencies.py
lake build GIR GIRTests
python3 blueprint/checks/check_declarations.py
bash scripts/check.sh
```

## Fixed-schedule exact counter

The qualified #76 functional counter (full run 47935122377, original head cf0a570c50aecfea257a9da7d92e755817826f81) is ported in #66 to `GIR/Complexity/Composition/UniformCount.lean`. It reuses `scheduleScale`, `scheduleRate`, and `scheduleThreshold`; the reciprocal selector equality is explicit. All existing #10 functional results are already present in #134. New combined kernel qualification is required. This is not a proof of the measured leaf or end-to-end bit complexity.
