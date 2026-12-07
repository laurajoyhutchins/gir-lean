# Proof roadmap

## Imported core

Source-pinned candidate integration through upstream PR #543. Historical kernel replay is documented in docs/source, but the new package must be independently checked.

## Open obligations

1. Complete occurrence-copy bijection and size overhead.
2. Establish Cartesian enumeration multiplicity, split-side advice checks and advice-fibre enumeration.
3. Prove remote-selection expansion, truncation, unique ownership and coefficientwise correctness for the actual counter.
4. Show totality and all-input admission, including small inputs.
5. Prove uniform parameter, representation, allocation and bit-operation costs; connect to a named finite-alphabet machine.
6. Compose with disjoint counting sparsification and prove the resulting subexponential bound for the same executable algorithm.

## Migration policy

The baseline preserves exact source blobs. The mathematical refactor extracts reusable definitions and algebraic lemmas, preserves existing public declaration names and bodies, and removes reverse dependencies from retrieval to counting. Independent replay is required before admission. The next step is to replace the concrete prepared-representation dependency in counting with a scheme interface. Complexity modules will be added as actual obligations are discharged. The shared sparsification adapter (#532), draft theorem graph (#529), separate frozen acceptance contract (#538), and qualification-only branch (#539) must not be treated as proved core imports. No Rust or compiler dependency belongs in the mathematical core.

The scheme-parametric executable engine has been extracted. Next discharge the abstract contract for the concrete adapter and port the counting lemmas to the generic interface, then prove the generic counting theorem. The new module is not an assumed theorem.

Generic Cartesian expansion and local assignment inverse laws now have candidate representation-independent proofs; concrete compatibility lemmas specialize them. `scheduled_view_properties` exposes the already established geometric conditions to the abstract interface. Remaining contract obligations are incidence permutation including signs, local advice checks, and existence/uniqueness of advice fibres. Independent exact-head replay is required.
