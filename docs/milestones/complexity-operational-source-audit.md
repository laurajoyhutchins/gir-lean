# Operational infrastructure source audit

Pinned upstream: openai/math at 4eaee87548250b2682affda7d05d947c05554bae. Source audit: the full recovery kernel/axiom qualification passed at 1b908b799a4e67a70b84f402a1598fcf2eb8920c (run 47886201232). The exact source closure now resides in vendor/OAI and the audit is part of GIR/Complexity/Operational.lean. The actual GIR finite-machine leaf implementation is still open.

## Threshold selection

SparseBudgetProgram.lean (5c0c27f4e44abbfdbe07598c9a851411c4b2b249):
- searchCost_polynomial: for each k there exists K, for all positive binary words s, searchCost k s <= K*(s.length+1)^3.
- commandCost_polynomial: same bound for commandCost k s.
- program_execution_space: k >= 2; exists K uniform in positive binary word s; finite Trace terminates with words M and B, M decodes to chooseM k 1 (toNat s), B decodes to 4*M^(k-1). Both total steps and each trace prefix's dataBits <= K*(s.length+1)^3.

This is a constructive finite-program parameter selection guarantee, stronger than merely showing a rational threshold exists. With width fixed at 3 it charges polynomial time and space in log s. The representation of s and the connection to chooseForSigma_reciprocal must still be proved at the actual boundary.

## Native DFS

DFSVisit.lean (8350a7f0c752df4fca1a06cbb19272bf4400d429):
- LeafContract k threshold parameterBound leaf time space is a proposition about one concrete Code. For any raw F and Data d, Valid k F, LeafReady k threshold parameterBound F d, terminal selector, and per-stack bound imply an actual BoundedEval with t <= time and LeafDone F d e. It is not an arbitrary unit-cost count oracle.
- visitTime includes 9*bodyLength+11, selectorCoefficient(k)*(bodyLength+thresholdLength+1)^4+1, max(621000*(4*bodyLength+3)^2, leafTime+100*(n+1))+1, and cleanup (2*bound+3)*257+1.
- body_refinement requires the concrete boundary and leaf contract, dimension word at stack 264 (4*M^(k-1)), ambient word at stack 267 (n), representation lengths, accumulator+rawCount <= 2^n, all per-stack limits and explicit workspace inequalities.

DFSNative.lean (9ffff4e3edf8b97e42b34350ccc11b2349d69b0c):
- remaining_bytes_le bounds the serialized retained stack by frontierBound(formulaBound n k, F.length*k), assuming the actual normalized transition trace, width and M>=2.
- normalized_loop requires the same concrete leaf code, normalized boundary, all workspace bounds, parameter and ambient words, and an executable leaf contract. Do not replace LeafDone with an abstract algebraic equality.

SparseDFSResource.lean (c322c1aaf52b6cb66551c3261d4ce2e22c81fba3):
- finishVisit_execution_space gives Eval within (2*bound+3)*257+1, clears low stacks and stack 265, preserves other high stacks, updates the flag and maintains the prefix per-stack space bound.
- finishVisit_boundary_space refines the final boundary to boundaryBound while keeping execution prefix space <= space.

These theorems can be recovered as a later finite-machine phase; the first recovery workspace deliberately has no actual GIR leaf Code.

## Arithmetic and machine compilation

BinaryArithmetic.lean (d0e68bf4bda1c34464e5e25f08e8f51d3ba6f66d):
- addRun_correct_and_cost c xs ys proves toNat(output)=toNat xs+toNat ys+bitVal c and event-list length <=12*(max(xs.length,ys.length)+1).
- mulRun_correct_and_cost xs ys proves toNat(output)=toNat xs*toNat ys and event-list length <=40*(xs.length+1)*(xs.length+ys.length+1).
- These count events in the unsigned arithmetic implementation. Need signed encoding, subtraction/compare and canonical zero; prove that actual GIR operations refine these events and that machine/storage operations are charged. Never substitute Nat arithmetic event cost for Lean Int execution without refinement.

StackAdapter.lean (a7166cff66c6531db80cc5ea83352aa7bc6f20b7):
- adapted_trace transfers a finiteMicroStep trace to a stackStep trace of the same length.
- compiled_execution transfers RunsIn of the source machine to RunsIn of compiledMachine at overhead(machine)*time.
- The BitMachine interface and integer-output convention must be checked before using it for exact counts. Trace simulation alone does not establish preservation of a binary integer output.

## Exact width-three charging constants

SparseCharging.depthConstant k M = 4 * sum_{j<k-1}(3*M)^j.
SparseCharging.rightConstant k = 4 * sum_{j<k-1}3^j.
Thus at k=3 the depth coefficient is exactly 4+12*M and the right-step coefficient is 16. These are direct arithmetic consequences of the source definition, not yet separately kernel-replayed specializations.

The semantic visit bound therefore has a prefactor ((4+12*M)*n+1)^2. With M=O(s log s), this is subexponential in original n under the proposed s=Theta(log log n), and the threshold computation itself has the recovered polynomial-in-log(s) resource bound. This does not yet cover GIR enumeration, preprocessing, signed coefficient sizes or machine execution.
