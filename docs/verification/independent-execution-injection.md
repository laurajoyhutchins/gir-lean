# Independent execution-injection audit

This branch introduces a second proof track, not a replacement for the frozen acceptance theorem. It leaves the certified source closure unchanged.

## Established target statements

* `ExactTrace`: an actual nonhalting transition occurrence for each element of a trace, ending at first output. Trace uniqueness is independent of a resource bound.
* `exponential_execution_impossible`: an injective map from occurrence indices into `Fin (2^H(n))`, with separately proved `SublinearExponent H`, contradicts a lower bound of `2^(n/q)` eventually for every positive integer q.
* `concreteDFS_visit_injection`: the real DFS start/next orbit has a preorder occurrence code consisting of path length and positions of right edges. The bounded path space is constructed from the actual sparsification threshold and charged path facts. It includes internal visits, and does not invoke the existing scheduled runtime bound.

The last result uses the existing exact orbit/tree correspondence and rare-branch charging. The abstract path-position injection already exists in the vendored BranchTree module; this branch connects it to executable visit indices. This is complementary verification, not an independent reproof of the charging lemma.

## Remaining end-to-end obligations

1. Make each local execution phase produce occurrence addresses, including preparation and rejected candidate checks, advice-cursor internal transitions, masks, axes, cluster assignment visits, polynomial allocation, dense coefficient pair updates, and signed accumulation. Use actual controller orbits and local operations; do not use any aggregate time bound to manufacture a rank.
2. Compose a tagged dependent sum/product of addresses over actual DFS visits and their local traces; distinguish repeated operations and the transitions into/out of each phase. Prove total cardinality, and separately bound workspace and arithmetic sizes for the compiler.
3. Transfer addresses to the actual fixed finite Boolean-stack program or prove an independent compiler event-address refinement. Charge initialization, output decoding, and polynomial input length. The typed `Stepped` trace alone is not the frozen TM2 execution.
4. Audit the transitive declaration dependencies; no use of `theMachine_accepts`, `sparsifiedCounter_exact_subexponential`, `wordCounter_exact_subexponential_on_width3`, or an aggregate time bound to define the encoder.

All statements here are candidates until checked by Lean. No claims of full independent acceptance or hosted qualification are made.

## Prepared traversal composition

`ExecutionTraversalInjection.lean` instantiates the exact trace and block-address construction for the real guarded advice/axis/advice/mask controller. A guard rejecting a cursor visit has an empty body trace but still pays one handoff. For A = twice the advice tree's node count, M = twice the mask tree's node count, w = width and a contraction address domain of size B, the complete prepared traversal has address capacity A*(w*(A*(M*(B+1)+1)+1)+1). The premise is a local contraction trace injection, not a resource envelope for the full traversal. The output map contributes no typed transitions; its bit cost is still a compiler obligation. These are unqualified proof candidates pending CI.

## End-to-end candidate

The new root is `GIR.Complexity.PolyTFinalTheorem.theMachine_accepts_via_injection` in `ExecutionFinalInjection.lean`. It targets the identical frozen `theMachine` and `Accepts` contract. The independent time argument counts actual sparse DFS occurrences, the guarded advice/axis/advice/mask traversal, allocation, cluster assignments, color folds and the bind/readout events. It uses the original numerical dimension schedule and generic binomial estimates, not the previous aggregate DFS time theorem. `ExecutionTraceWorkspace` proves that a separately supplied workspace/output run may be stripped of its padded time and reconstructed with the exact first-halt trace length. The existing dense workspace proof is reused for this purpose; its time parameter is discarded. The local preparation producer's existing resource proof, the frontier/accumulator size invariants, and the fixed compiler's polynomial overhead theorem are reused. This is a second **typed runtime** derivation with shared certified compiler and workspace, not a separately constructed injection on every Boolean-stack microtransition. The latter would require another compiler-level refinement. All new statements remain proof candidates until CI/kernel and dependency audit pass. No existing certified source file is changed.
