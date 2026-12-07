# Mathematical dependency contract

The intended proof is a composition of independent retrieval, counting, reduction and complexity results, not a monolithic construction.

- Foundations, Algebra and CSP: independent finite objects and laws.
- RobustRetrieval: the constant-weight decoder and signed linear recovery; no geographic construction.
- Geography: concrete placement, prepared decoder, advice, locality, recovery and functional scheme contract; no counting algorithm.
- Counting: coefficientwise algebra adapter, actual counting and locality reasoning; consumes the prepared interface.
- SAT: occurrence-copy reduction independent of the counting algorithm.
- Results: composition of reductions with executable counting, ultimately uniform bit complexity.

The current prepared object still contains concrete placement, slots and masks, and the marked decoder computes its constant through RIR. Hence the counting implementation still has a transitive dependency on the concrete construction. This is an intermediate refactor, **not** proof of representation-independent counting. Next extract a scheme-parametric executable counting view with exact finite index, incidence coverage, signed decoder, split-advice and budget properties; prove the concrete view specializes to the existing computation before moving proofs. Do not introduce unused speculative interfaces or alter the algorithm to simplify proofs.

Preserve original theorem/definition names; module paths are not declaration namespaces. No final ETH claim. The dependency script rejects backward imports, including transitive ones.

## Scheme-parametric engine

`GIR.Scheme.Executable` exposes finite addresses, incidence accessors, explicit signed terms, the advice constant, flat domains and local split checks. `GIR.Counting.Algorithm` depends only on this interface and generic algebra/finite words. `preparedView` is the occupied-copy adapter. The production entry `countPrepared` delegates to `countScheme`; exact definitional correspondence theorems cover the decoder, clause, cluster, contraction and full loop. Independent no-RIR fixtures exercise the same engine.

`GIR.Scheme.Contract` records proposed functional hypotheses (incidence correspondence, exact recovery, marker locality, coefficient budget and unique advice fibres). The concrete scheme has not yet discharged the full contract, and the coefficientwise correctness theorem has not yet been generalized. No resource or ETH claim follows from this extraction.
