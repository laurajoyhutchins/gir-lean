# Counting sparsification recovery status

Source audit at GIR 8acc96801062419c82f00f46c9796337a219c4a7, upstream 4eaee87548250b2682affda7d05d947c05554bae, historical 446b4bdc36340eea298111b1ce37e304cf19ae95. This is a staged source recovery and candidate integration, not a passed kernel receipt.

| Component | Status | Obligation |
|---|---|---|
| CNFNormalize | Exact source staged | Replay; connect raw GIR conversion in both directions and to actual input validation |
| SparseBudget | Exact source staged | Replay; prove normalized terminal literal-slot bound |
| SparseCountProgram | Exact source staged | Replay; semantic visits, not machine time |
| Historical ConstructiveDFS | Exact source staged | Replay; prove complete actual leaf |
| Raw-list bridge | Candidate Lean source | Replay; actual GIR count equivalence |
| Sharp visit transfer | Candidate Lean source | Replay; reachable-leaf contract and computable fuel |
| SparseBudgetProgram, DFSVisit, DFSNative, SparseDFSResource | Not migrated | Recover operational closure; refine integer-output leaf machine |
| BinaryArithmetic, StackAdapter | Not migrated | Signed semantics, storage, count output, actual event correspondence |
| GIR support, magnitude, enumeration | Open | Prove on countScheme, foldChoices, foldMasks and actual sparse products |
| Coupled uniformization | Conditional arithmetic only | Prove parameter-explicit cost and all overheads |
| End-to-end theorem | Open | No assertion |

## Source-verified statements

- SparseCountProgram.mass_step (M : Nat) (s : State n): mass (step M s) = mass s.
- SparseCountProgram.total_eq_count_of_finished: if (run M t (initial F)).pending = [], its total equals count F.
- SparseCountProgram.exists_normalized_finished_visit_bound: for raw clause lengths <= k, 2 <= k and positive rational sigma, there exists t with normalized traversal equal to the empty pending list and rawCount F; t <= (depthConstant(k,M)*n+1)^2 * 2^(sigma*n), where M = chooseForSigma k sigma.
- SparseCountProgram.pending_length_le_literalMass: requires 2 <= M; frontier length <= literalMass F + 2.
- SparseCountProgram.total_binary_length_le: binaryNat accumulator length <= n+1.
- SparseCountProgram.Descendant.widthAtMost: width is preserved under actual selected branches.
- SparseBudget.leaf_occurrences_le_power: positive k, 2 <= M, clause card <= k, select F M = none imply each variable's clause incidence count <= 4*M^(k-1).
- SparseBudget.chooseForSigma_reciprocal: positive s and sigma=1/s gives chooseForSigma k sigma = chooseM k 1 s.
- SparseBudget.chooseForSigma_sharp: exists positive real K, uniformly for rational 0 < sigma <= 1, M <= K/sigma * log_2(2/sigma). This does not charge search execution.

All exact source statements and bodies are staged under research/complexity-recovery/upstream/lean; transitive sources are materialized at the pin, rather than copied from a moving branch. The previous inventory remains intact.

## Coupled rate obligations

Write s=max(3, floor(log2(floor(log2(n+2))))), sigma=1/s, r=s^5, a=1, b=g=r. The recovered threshold theorem yields M=O(s log s) at width three. Conditional on the leaf rate alpha_GIR=O(log r/r) with uniform constants and on N<=4*M^2*n, the composed principal rate is 1/s+O(log^3(s)/s^3). Neither conditional input is qualified here. Track all additive preparation costs, padding/direct branch, input length and binary output length, and parameter computation. The schedule must be selected once from the original ambient dimension, not reset independently per leaf.

The local environment used for this commit had no lean/lake/elan and no GitHub DNS resolution. The staged isolated build recipe is not evidence of successful verification; no declaration is promoted to the public GIR import root until replay and axiom audit pass.
