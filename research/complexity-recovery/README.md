# Counting sparsification recovery workspace

Status: **candidate, not kernel-qualified**. These files are excluded from the public GIR import root and existing no-Mathlib build. The user-facing proof does not depend on the old ETH repository.

The three upstream Lean roots are unmodified Apache-2.0 source at 4eaee87548250b2682affda7d05d947c05554bae, with original module names and license retained. The historical callback is unmodified MIT source at 446b4bdc36340eea298111b1ce37e304cf19ae95; copyright Laura Joy Hutchins, 2026; the repository MIT LICENSE applies to it. No upstream NOTICE was present at the pinned root. The source manifest records original Git blob identifiers. The preparation script resolves only transitive OAI imports, using the pinned upstream Mathlib revision and Lean v4.34.1; it rejects unexpected dependency families and mismatched source bytes. LeanCompat imports Mathlib as a whole, so this is not a core-only build.

Run from the repository root:
```sh
bash research/complexity-recovery/verify.sh /tmp/gir-recovery-fresh
```
Or use `prepare.py --upstream /path/to/openai-math /tmp/gir-recovery-fresh` to reuse a checkout. The isolated Lake workspace generates a source closure manifest and records the build and axiom logs. No successful run is asserted by this commit.

## Candidate adaptations

- Recovery/Bridge.lean: raw ordered literal conversion and exact count over the same ambient Fin n. No conversion of arbitrary Finsets to executable lists is asserted. The list predicate is explicit; connection to the complete GIR counting algorithm remains open.
- Recovery/VisitTransfer.lean: replay the exact historical callback against a finished semantic traversal; inherit the quantitative visit bound rather than demanding the coarse potential certificate. Completeness remains a hypothesis for all terminal formulas. It must be narrowed to reachable width-three normalized leaves or discharged there by a refined callback contract.
- Recovery/ConstructiveDFS.lean: original Option-based traversal and proofs, no new claims about its native execution.

## Remaining proof boundaries

SAT.occurrences counts clauses containing a variable, not literal slots. To infer N <= 4*M^2*n, prove each reachable terminal clause is non-tautological (hence at most one literal per variable), double-count incidence, and use a duplicate-free executable list serializer. Do not use Finset.toList as a costed canonical serializer without checking computability and cost. Empty clauses require an explicit zero-count path. Ambient unused variables must be counted exactly once; the current GIR occurrence reduction stores an unused multiplicity but its full equivalence is not qualified here.

At the audited GIR base, count3Run uses countRun, not scheduledRun. A leaf using the proposed (a,b,g) schedule needs an actual scheduled reduction wrapper and total correctness theorem, not merely a bound on count3Run. Do not change that interface in this recovery slice.

The recovered visit bound is existential. A finite, computable fuel or a terminating actual machine loop with proved cost is still required. A counter with exponentially many possible values must be charged by its binary length and actual updates, not by its representable range. The native DFS and signed arithmetic audit is the next phase; no bit-time theorem is asserted.
