# Reuse-first semantic complexity boundary

PR #249 qualifies existing infrastructure as a reuse-first alternative
to the unqualified bespoke CostedPlan prototype in sibling PR #247.
Retain #247 as a fallback without developing two competing backends.

## Imported experiment

35 unchanged Lean modules from Anthropic formal-math
6bb031d7ecd6f25331359cd20e5d4333f389da9b under vendor/anthropic.
The original license and notice are retained. SOURCES.json records
each source path and Git blob. The module paths are preserved; the
isolated optional Lake target does not enter the default GIR build.
The original toolchain is Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474; GIR uses 4.34.1,
d13f23b723b8a846827a245b89c10fc7d3f11612.
Do not change GIR's toolchain to accommodate this probe.

Run: lake build AnthropicProbe
The probe exercises fun_prop for signed arithmetic, imports list/table
and stepped computation support, and audits key axioms. This is a
candidate target; it has not been kernel checked on the GIR toolchain.

## Reuse mapping

- ToTuring.PolyT / Closure: typed functions, composition, cases,
  bounded folds with a resource invariant.
- Lib: binary naturals, integers, Boolean and list operations, tables.
- Poly.IsPoly: stepped init/step/out polynomial-time certificates.
- Machine.Host: construction of one fixed Mathlib machine from those
  certificates; no manually allocated GIR-specific registers.

The import closure still contains upstream paper-level statements
and a network definitions module. Keep them isolated; do not rely on
upstream paper-specific correctness theorems as GIR assumptions.

## Actual remaining adaptation

Host.exists_tm restricts reachable state size to polynomial in input
length and the result to Bool. Generalize the existing host bound to
a polynomial in both encoded input length and reachable state size,
times the number of abstract steps, and generalize the output epilogue
to an encoded natural count. Prove the bound for the same fixed machine
and all admitted inputs; account for representation size, copying,
initialization, output and all intermediate states. An existence theorem
must witness one finite machine independent of input and selected
parameters. Do not claim executable extraction from PolyT (a Prop)
without additional work: the high-level GIR program remains the actual
executable whose refinement must be demonstrated.

Then certify a small GIR fold against PolyT, using coefficient-width
and prefix invariants already in GIR. Reuse measured iteration #229 and
existing uniform envelopes for the actual stepped execution. No preloaded
contraction stream, unit-cost unbounded primitive, external fuel or
reference counting oracle may close the final bound.

Only after this vertical slice qualifies should we decide whether the
external backend supersedes manual machine plumbing. Keep existing
qualified machine proofs and active integration branches intact.
Full kernel qualification is a milestone gate; focused proof and axiom
checks are the development gate.

## First host adaptation (candidate)

GIRHostSize.lean generalizes the existing host theorem to a bound
c*(T+1)*(inputLength+S+1)^c for arbitrary reachable state size S,
with the identical host program and Boolean output. It changes only the
polynomial accounting, reusing all machine traces. Natural output and
actual GIR transition certificates are still outstanding.
The focused workflow now selects AnthropicProbe for this research branch;
full replay remains required at readiness. Earlier broad focused replay
failed on unrelated GIR modules and did not check the probe.

## Exact-output preparation (candidate)

GIRHostTerminal.lean retains the original typed terminal value in the
existing Boolean completion loop. The completion marker is derived from
M.out by a reusable PolyT option eliminator. The loop command is unchanged;
the strengthened trace theorem returns the actual terminal state and its
exact result. The proposed remaining epilogue is a certified result reader
on that state and a designated finite-symbol output stack, rather than a
new GIR binary output program. This still needs a final machine output
certificate and focused qualification. The first focused attempt failed
at Lake module registration (unknown ToTuring prefix); the optional target
now registers all imported module roots.

## First GIR fold (candidate)

GIRSignedFold imports the original GIR.Algebra.Evaluation.atOne function.
The signed-addition length inequality handles cancellation using absolute
magnitude bounds and the upstream binary encoding length. PolyT.foldl_add
certifies the ordered readout using the actual input list; each increment
of encoded accumulator length is at most the encoded input length. This
is a small scalar readout, not ownership or geographic contraction. It
must pass the isolated probe before the next vertical slice is attempted.

## Result host (candidate)

GIRHostResult.lean connects the existing PolyT out fragment to the
retained terminal state. It designates the existing main stack as the
output stack and clears the Boolean marker in one generic step. The
result encoding is wd (some b) over the finite Sym alphabet; for Nat
this is the existing framed binary representation. No GIR-specific
arithmetic or serialization code is introduced. The result theorem
retains the arbitrary-state-size bound and quantifies one fixed machine
before all inputs and run parameters. Kernel qualification pending.

The earlier focused run 48441020491 did build GIRHostSize and report
only propext, Classical.choice, Quot.sound for exists_tm_size. The
full probe failed on two upstream list proof scripts and the terminal
adapter; compatibility repairs are recorded separately.

## First native GIR operation (candidate)

PolyTSignedTotals.addInt_poly uses PolyT.of_wd to transfer a certificate
for the ordinary pair-of-naturals encoding to the actual existing GIR
SignedTotals.addInt operation. Its sign test, magnitude and natural
addition are imported primitives. addInt_exact reuses the original GIR
algebraic theorem. This is one real accumulator callback, not the full
ownership-filtered traversal; the latter still requires a certificate
for owner and a prefix representation-size bound. The module is not
imported by the default GIR root. The focused research target includes it.

## Ownership-filtered accumulation (candidate)

The focused run 48478540466 kernel-checked the original signed accumulator
callback and both typed terminal-state lemmas. The failure was the
missing GIRHostResult Lake registration after a concurrent signed-fold
probe change; both roots are now registered.

PolyTOwnedFold certifies ownerScan via the existing list take/drop/any
and comparison primitives, the actual signed accumulator callback, and
the original ownedScanFold with PolyT.foldl_add. The length bound grows
only with the input coefficient encoding; every term is visited, with
no precomputed ownership flag. ownedScanFold_eq transfers the certificate
to the original ownedTotals. The new proof is a candidate pending
focused qualification; it does not establish producer generation or
end-to-end uniform counting.
