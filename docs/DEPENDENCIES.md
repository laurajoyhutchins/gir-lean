# Mathematical dependencies

The proof separates existence of a geographic retrieval scheme from the counting theorem that consumes it.

- Foundations, Algebra and CNF: independent finite objects and algebraic laws. Sparse polynomial definitions, coefficient equivalence, evaluation and ownership/degree lemmas live in `GIR.Algebra`; scheme-dependent degree propagation remains in `GIR.Counting`.
- RobustRetrieval: constant-weight addresses, signed inclusion-exclusion, recovery and advice bounds.
- Scheme: executable retrieval interface and mathematical contract, with declarations in `GIR.Scheme`. The counting algorithm consumes this interface without depending on the geographic construction.
- Geography: construction and certification of the concrete scheme, in the unified `GIR.Geography` namespace. Embedding and occupied retrieval share this namespace.
- Counting: generic marked decoder, cluster factors, Cartesian expansion, locality and coefficient ownership.
- SAT: independent occurrence-copy reduction and counting-preserving sparsification.
- Complexity: quantitative bounds, finite-machine refinement and future uniform composition.
- Results: composed correctness and eventual uniform bit complexity.

`GIR.Counting.SchemeCounter` imports only the executable scheme and generic mathematical foundations. `GIR.Geography.preparedView` specializes that interface to the occupied-copy construction. The public counter delegates to the generic engine; exact specialization results and independent finite fixtures are part of kernel qualification.

`SchemeValid` specifies incidence correspondence, exact recovery, finite locality, degree budget and unique advice fibres. The concrete certification and generic counting theorem are now proved; the fixed-parameter sparsified count consumes the exact scheduled leaf theorem. Cost bounds must be proved for the same executable computation.

The dependency checker enforces the import boundaries and constructs the replay order. A module's location expresses its mathematical role; no external research repository is required to build or understand the project.

The local OAI library under `vendor/` contains the pinned source closure required by the sparsification and operational proofs. Only the sparsification and complexity layers import it directly. Its original mathematical declarations are preserved, not recast as assumptions. `python3 scripts/verify.py vendor` validates every source blob and the import closure offline. The GIR default build uses the same pinned Mathlib revision as the successful recovery build.
