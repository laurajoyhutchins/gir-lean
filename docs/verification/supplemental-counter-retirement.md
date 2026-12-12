# Candidate retirement of supplemental counting backends

Base: 0f32d0023cdf6bcac63b3f7fc84deef57ca3097b (verification refactor #316). This is an unqualified deletion candidate, not a statement of kernel-verified redundancy.

The maintained executable contraction uses the bounded coefficient table and its compositional refinement. The supplemental sparse projected-list counter and zero-cap scalar-only counter provide alternative mathematical implementations; the latter is not selected by the compiled traversal. Remove their explicit test-root imports and the four implementation-specific source modules as one candidate. Keep the ownership projection, mixed-radix indexing, bounded coefficient table, common MarkedAlgebra and relational interpretation, and the original scheme counter specification.

| Candidate module | Source lines | Role |
|---|---:|---|
| `GIR/Counting/OwnershipQuotient.lean` | 35 | Alternative sparse projected counter |
| `GIR/Algebra/OwnershipInterpretation.lean` | 162 | Sparse projected-list algebra |
| `GIR/Counting/ZeroCapScalar.lean` | 67 | Scalar-only alternate traversal |
| `GIR/Counting/ZeroCap.lean` | 62 | Scalar-only ownership boundary |

All four are absent from the historical frozen acceptance manifest. The maintained blueprint chapters and current public README do not link these declarations. This is a source-level indication, not a proof of absence from the elaborated dependency graph. The zero-cap optimization may still be useful in future; its proof remains recoverable from the exact parent commit. Do not remove the scalar interpretation primitives or the bounded quotient itself.

## Acceptance conditions

- Obtain the exact-parent #316 schema-3 inventory and confirm no declarations owned by these four modules are in the acceptance, existence, or maintained public corollary dependency closure.
- Verify source graph, live imports and tests; resolve no failure by weakening a theorem or dropping a maintained assertion.
- Run pinned Lake build and independent fresh replay including every maintained module, test and native fixture; audit axioms and blueprint links.
- Coordinate with #312 and #315/#319 (list coefficient refinement and selection/marked-reference changes), #317 (contract relocation), and #310 (constructive executable compiler).
- Only merge when the integrated tree passes qualification. The candidate does not change any final theorem statements or execution definitions.
