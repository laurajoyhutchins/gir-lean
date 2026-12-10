# Semantic cost boundary (candidate)

Base: #244, e7342ad19d973e9176298bf8a01d9426983eb2e5.

The proof of GIR should specify executable operations, their mathematical
semantics and their size-sensitive resource bounds. It should not assign
registers, restore workspaces, or choose the physical instruction sequence
for each mathematical operation.

## First step

CostedPlan.Plan packages a fixed macro, a typed semantic function, a source
visit bound, and a refinement proof for every state satisfying its input
representation contract. CostedPlan.compose links actual output to actual
input with a single generic proof. CostedPlan.primitive uses the existing
CoarseSimulation compiler and polynomial simulation bound. The binomial
adapter reuses binomial_block without adding arithmetic instructions.

This is a narrow interface prototype, not an automatic compiler for Lean.
In particular, physical layouts are still chosen by backend adapters;
sequential composition requires the exact same intermediate boundary.
The binomial adapter requires preloaded unary arguments and does not
establish a general ABI or a raw-input preparation theorem.

## Shared measured loop

CostedPlan.whilePlan specializes the existing measuredWalkCertificate to
MacroCmd.Run, counting visits while existentially retaining actual native
time. It composes a single fixed body, an actual register guard, a finite
ordered cursor walk, a residual visit budget, and a terminal false guard.
Its output boundary explicitly records termination. No additional loop
induction or physical semantics is defined. The physical peak-space
adapter remains separate; the time/visit certificate alone does not
establish a tight live-space bound. IndexedRecordTraversal.loopPlan now instantiates it for the actual framed
record iterator; AdviceTableTraversal.adviceLoopPlan specializes the
adapter to the signed advice callback. The existing native exact-time
theorem and the new macro certificate share body_run, removing duplicate
parser/callback proof obligations. The old precise native-time theorem
remains for consumers requiring its tighter sum of local costs. Local
allowances remain explicit admission obligations. The two initial
framing operations still require composition at the plan boundary.

## Cutover criteria

1. Define shared representations of signed binary integers, Boolean vectors,
   bounded arrays/records and list cursors. Treat encoding size and operand
   width as mathematical proof obligations, but keep port assignments and
   framing in the backend.
2. Lift the shared measured iteration machinery (#229) to semantic
   boundaries, including the actual ordered-prefix invariant and loop
   guard. Charge guards, copying, allocation and cleanup, and do not
   replace enumeration with a host oracle.
3. Provide hygienic layout allocation, generic framing/relocation and
   scoped temporaries. Prove these once against the same finite-alphabet
   backend. Keep static code and polynomial overhead independent of
   the input-selected GIR parameters.
4. Adapt already qualified arithmetic, retrieval and dense coefficient
   operations. Use the canonical ownership quotient and dense work where
   the convergence branches select them; do not revive obsolete sparse
   insertion services.
5. Express raw input preparation, sparsification, occurrence reduction,
   geographic generation and accumulation as semantic plans, with
   a checked relation to the existing total exact computation. Bound
   every reachable resource dimension and all actual primitive visits.
6. Apply the coarse uniform simulation theorem to one fixed compiled
   program with actual encoded inputs and outputs. No preloaded stream,
   uncharged preparation, free cost function, oracle or external fuel.

## Retirement rule

Do not delete qualified physical proofs simply because they are low-level.
Reuse the generic backend theorems; retire GIR-specific framing, relocation,
controller reset and exact trace arithmetic only after replacement
contracts preserve exact output, termination and the uniform resource
bound. In particular #215 and #242 identify desirable eventual reductions
in manual port plumbing, not deletions authorized by this prototype.

The first migration target is a small arithmetic/collection pipeline, then
one measured iterator, before changing the full geographic producer.
Do not fork the active #206/#244 or dense cutover workers.

## Qualification

The two candidate Lean modules must receive a focused kernel check and
axiom audit on the pinned Lean toolchain. They are not wired into the
public import root until focused qualification. Full kernel replay is
the milestone gate; this prototype does not assert a verified new
end-to-end runtime theorem.
