# Reuse inventory: counting sparsification and operational costs

Static theorem-level source review. Historical ETH main at 446b4bdc36340eea298111b1ce37e304cf19ae95; upstream math pinned at 4eaee87548250b2682affda7d05d947c05554bae. No new Lean replay or changes to runtime interfaces. The following is a migration map, not a claim of verified GIR composition. Keep GIR independently understandable; no wholesale dependency on the historical project.

## Disjoint counting sparsification: high-priority reuse

Upstream prefix: lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/DisjointReuse/ at the pinned math revision.

- CNFNormalize.lean (blob ef06070f3066e2c76aa5bbbcc6ad8f2f7e415a97): eval_formulaSet, rawCount_normalize, normalize_width_le, rawCount_eq_zero_of_empty_mem. List semantics and normalization preserve ambient Fin n, including unused variables. Establish GIR list/Finset literal and count bridge before porting. Preserve polarity, duplicates, empty clauses, tautologies and ambient count.
- SparsePriority.lean: candidates_length_le, clause_card_le, violatingCandidates_length_le, select_has_priority, select_none_degree_lt. Candidate list bound (w+1)(2n+1)^w 2^w. Reuse exact priority and disjoint children (including negated-core unit clauses in childB), not Mazor–Pass decision-only branching. Prove actual list selector refinement or reuse fixed command.
- SparseCharging.lean (blob d1824bfc145c983d173ab4221209b7a1c53b8ec5): SelectedPath.length_le, SelectedPath.count_true_mul_le; with width w, M>=2, normalized antichain and no tautologies, path length <= depthConstant(w,M)*n, right steps*M <= rightConstant(w)*n.
- SparseBudget.lean (blob 3677753d962ad538efca9704f74d1edbf6578be7): choose_bounds, chooseForSigma_sharp, leaf_occurrences_le_power. For positive rational sigma <= 1, M=O_w(sigma^-1 log(2/sigma)); terminal formula of width w has at most 4*M^(w-1) occurrences per variable. For width 3, total literal occurrences <=4*M^2*n (prove sum over variables in GIR bridge; handle empty rows).
- SparseCountProgram.lean (blob f53823cc760fc6241faffb6f7800d76696d5b7e0): mass_step, Transitions.finished_count, total_binary_length_le, pending_length_le_literalMass, Descendant.widthAtMost, exists_normalized_finished_visit_bound. The latter gives t with run finishing at rawCount F and t <= (depthConstant(w,M)*n+1)^2 * 2^(sigma*n). Requires raw width bound, w>=2, sigma>0. This is a semantic visit bound, not native bit runtime. It counts the reference step whose terminal invokes count.
- Old ETH eth/proofs/QueryStreamConstructiveDFS.lean (blob 5492b75a9f4ff40b67ad6966f8fef1c3a249656c): stepRun_sound, stepRun_complete, runFuel_sound, runFuel_complete, countRun_sound, countRun_complete. Executable Option leaf callback with separate soundness and completeness, explicit depth-first frontier; no SAT.count in executable traversal. Completeness uses potential<=fuel, a deliberately coarse exponential certificate. Need sharper visit-bound transfer to actual traversal and prove cost of fuel representation/maintenance, not enumerate all possible fuel.
- Old ETH eth/proofs/QueryStreamOuterTotality.lean (blob 64a58fa09a2cf5d416eefb1635180cf22259c06f): terminalRun_sound/complete, countAutoRun_sound/complete, countSATWith_correct. Conditional exactness only, requires actual terminal leaf success. Not an end-to-end GIR theorem.

## Existing operational machinery, not merely source-level counters

- SparseBudgetProgram.lean (blob 5c0c27f4e44abbfdbe07598c9a851411c4b2b249): finite command parameter search for 1/s; search_eval, searchCost_polynomial, command_eval, commandCost_polynomial, program_execution_space. This is useful for uniform parameter choice and does not require an external parameter oracle.
- DFSVisit.lean (blob 8350a7f0c752df4fca1a06cbb19272bf4400d429): LeafContract, BoundedEval, body_refinement, visitTime. Explicit leaf command contract; not a completed GIR leaf implementation.
- DFSNative.lean (blob 9ffff4e3edf8b97e42b34350ccc11b2349d69b0c): normalized_loop, remaining_bytes_le, visitTime_mono. The existing native DFS loop is a strong candidate for reusable outer execution, conditional on leaf contract. Review its encoding and fixed stack/register interface and output conventions before adoption.
- SparseDFSResource.lean: finishVisit_execution_space, finishVisit_boundary_space. Explicit charged cleanup and prefix-space bounds.
- Upstream BinaryArithmetic.lean (blob d0e68bf4bda1c34464e5e25f08e8f51d3ba6f66d): addRun_correct_and_cost (<=12*(max bitlength+1) events), mulRun_correct_and_cost (<=40*(len xs+1)*(len xs+len ys+1)), addMachine_correct, addMachine_micro_correct. These are unsigned Boolean-list primitives; adapt to signed magnitude, subtraction, comparison, division and canonical encoding; prove actual GIR arithmetic refinement. No claim of signed Int multiplication or full compiler qualification.
- Upstream StackAdapter.lean (blob a7166cff66c6531db80cc5ea83352aa7bc6f20b7): adapted_trace, macro_stack_execution, compiled_execution. Fixed machine overhead; inspect BitMachine Boolean-answer contract before reuse for integer-output counting. Do not import a decision theorem as a counting-output theorem.
- Old ETH eth/docs/m3-tm2-resource-evidence.md and eth/src/counting/tm2_resources.rs: reproducible Rust source/microstep/primitive counts and independent transition oracle for bounded fixtures; not a formal whole-program bit bound. Use evidence methodology only.
- Old ETH eth/proofs/QueryStreamFiniteCursor.lean (blob 313826084eeae27329f5b09b15ee09ae1e70e5f3): scan_spec, run_bound, run_sound, run_complete. Generic finite search cursor counts visits, not cost of predicate or allocation. Applicable if adapting enumerator implementation, not automatic proof for GIR foldMasks/foldChoices.

## Already migrated; do not duplicate

GIR/RobustRetrieval/{AdviceBound,Binomial,RobustRetrieval,RobustRetrievalTable,RobustRetrievalPacket}.lean and GIR/Foundations/FixedBlocks.lean are the standalone descendants of the old Gir* and QueryStreamFixedBlocks modules. Old eth/docs/gir-robust-retrieval.md records original pinned kernel replay. Use current GIR declarations and replay them, not old receipts as current-head certification. The old signed contraction proofs are specific to QueryStream's ring/pair representation; no directly reusable GIR sparse polynomial support or l1 norm theorem was established by this review.

## Composition: two rates, not one

For a fixed outer rate sigma>0 and w=3, set M=chooseForSigma(3,sigma) and D=4*M^2. Then N<=D*n after the occurrence-copy reduction. If the uniform leaf takes poly(input)*2^(tau*N), total time is poly(input)*(depthConstant(3,M)*n+1)^2 * 2^((sigma+D*tau)*n), assuming selector/normalization/leaf conversion/accumulator costs qualified. For target epsilon, choose sigma<epsilon/2 and tau<epsilon/(2D), with slack for overhead. The same algorithm must realize all such bounds; fixed-rate families alone are insufficient.

Candidate explicit coupled uniform schedule (requires proof; no interface change):
- s=max(3, floor(log2(floor(log2(n+2))))) from original variable count.
- sparsifier rate 1/s, M=chooseForSigma(3,1/s), M=O(s log s).
- GIR leaf parameters a=1, b=g=r=s^5, fixed across leaves of this original instance (do not recompute outer tolerance from N).
- D=O(s^2 log^2 s), leaf principal rate O(log r/r), hence D*alpha=O(log^3 s/s^3)=o(1).
- k=O(r^2 log r), log K=O(r^2 log^2 r)=o(log n), P=Theta(K^5)=n^o(1). Thus even directRun for N<P costs at most 2^P times polynomial and parameter factors, subexponential in original n. On admitted leaves E<=3N<=3Dn and log S=O(k log(Dn+1))=o(n).
- Explicit input and output handling, uniform polynomial exponents, actual successful leaf execution and exact occurrence reduction still required. Rate bounds assume explicit variable universe or charge n and output length separately. No false inference from 2^o(N) under a growing density multiplier.

Alternative: retain fixed-rate restart with one fixed finite program and verified simulation. The above coupled schedule avoids nested unknown rate constants if the parameter-explicit cost theorem is proved. Do not change architecture without review.

## Ordered integration work

1. Assign sparsifier reuse to SAT/reduction owner; introduce self-contained width-3 count/representation bridge, recover exact branching and quantitative terminal theorem (and license/attribution check). No duplicate rival sparsifier.
2. Agree on fixed finite-alphabet count-output machine contract. Reuse relevant finite-command/compiler and binary primitives selectively; prove bridge to GIR operations. Decide dependency footprint and Mathlib import policy before copying.
3. Prove actual GIR foldChoices/foldMasks visits, intermediate support, signed l1 norm and bit costs. Existing QueryStream-specific bounds do not discharge them.
4. Prove explicit coupled rate schedule or verified restart and final composition, consuming exact correctness of the same executable. Recheck all declarations at pinned toolchain with transitive axiom dependencies and independent regression cases.

Sources: https://github.com/laurajoyhutchins/eth-disproof-rust/tree/446b4bdc36340eea298111b1ce37e304cf19ae95/eth/proofs ; https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Algorithms/SubexponentialSAT/SqrtLogSpace/DisjointReuse . Theorem presence and statements inspected; not independently kernel replayed. Prior claims of an L05 schedule or generic signed contraction cost are not used without exact matched declarations.
