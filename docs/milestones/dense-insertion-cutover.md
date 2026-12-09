# Dense insertion cutover

Candidate stacked on #239 at `b0f4a7f1301a5967d6424c0fabd921b8a8790c22`. This change actually deletes the standalone sparse insertion cursor, key comparator, terminal record splice, and fixed exponent-key encoder. The reference polynomial algebra, degree/mass proofs, and existing physical stream consumer remain.

- Canonical traversal: `countWithContraction` is shared by `countWithScheme` and `countWithSchemeDense`. The latter accumulates contraction scalars directly without materializing batches. `countWithSchemeDense_eq` is locally kernel checked (Lean 4.34.1; 24 contraction and 3 full count fixtures).
- Root imports select the dense linked update and uniform producer resources. No shim recreates any deleted module.
- This is a **draft retirement candidate**, not admission of the dense physical producer. Check the complete import graph, all remaining Lean targets and blueprint links before merging. Direct import scan was incomplete due connector call limit; main stream modules and producer integration points checked do not import the four retired modules. Exact-head arithmetic/update proofs on #239 remain pending.
- Preserve old sparse record consumer until measured dense convolution, local factors, owned suffix, and direct signed accumulation are installed in the actual leaf. Do not weaken final raw-input, exactness, uniformity or prefix-space requirements.
- P01/P03–P10 are explicitly re-scoped to the dense representation in the candidate completion ledger. C01/C03/L01 remain the existing acceptance boundaries until the physical direct-accumulator replacement is qualified.
