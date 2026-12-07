# Mathematical dependencies

The proof separates existence of a geographic retrieval scheme from the counting theorem that consumes it.

- Foundations, Algebra and CSP: independent finite objects and algebraic laws.
- RobustRetrieval: constant-weight addresses, signed inclusion-exclusion, recovery and advice bounds.
- Scheme: executable interface and proposed mathematical contract.
- Geography: construction and certification of the concrete scheme.
- Counting: generic marked decoder, cluster factors, Cartesian expansion, locality and coefficient ownership.
- SAT: independent occurrence-copy reduction and counting-preserving sparsification.
- Results: composed correctness and eventual uniform bit complexity.

`GIR.Counting.Algorithm` imports only the executable scheme and generic mathematical foundations. `preparedView` specializes that interface to the occupied-copy construction. The public counter delegates to the generic engine; exact specialization results and independent finite fixtures are part of kernel qualification.

`SchemeValid` specifies incidence correspondence, exact recovery, finite locality, degree budget and unique advice fibres. The full concrete certification and generic counting theorem remain open. Cost bounds must be proved for the same executable computation.

The dependency checker enforces the import boundaries and constructs the replay order. A module's location expresses its mathematical role; no external research repository is required to build or understand the project.
