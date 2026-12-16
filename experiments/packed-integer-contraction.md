# Packed integer contraction

Status: experimental; no change to the accepted counter, final theorem or
resource certificates. The Lean algebra module is a candidate awaiting kernel
replay; the differential experiment was executed successfully.

## Replacement boundary

Keep the existing geographic construction, marked counting proof, outer advice
and mask enumeration, and first-eligible owner. Replace the contraction table
arithmetic beneath `contractionWith`. Do not change the frozen contract.

There are two candidates.

### Exact prefix

At owner axis a, retain exponents 0 through a, evaluate subsequent variables at
one, and choose R = D+1 where D bounds the total degree of every product
contributing to the contraction (before cancellation). Set

    rank(e) = sum_{j=0}^a e_j R^j
    E(P) = sum_e P[e] B^rank(e)
    G = (c+1) R^a

where c is the inclusive cutoff. Reduce arithmetic modulo B^G. No retained
earlier exponent can reach R, so rank addition is collision-free; any term whose
active coordinate exceeds c has rank at least G and disappears. Readout sums
precisely the coefficients with every earlier coordinate > c.

This eliminates intermediate saturation, but G can be considerably larger than
the existing quotient. The existing logarithmic-support envelope appears
sufficient asymptotically if D is bounded by a polynomial in the existing
dimensions; this does not establish a better runtime.

### Guarded quotient (preferred)

Preserve the existing owner projection: earlier coordinates saturate at c+1,
the active coordinate truncates at c, and later coordinates are omitted.
Use a guard radix R = 2c+3, with the active digit most significant.

After projecting both operands, earlier exponent digits in a product are at
most 2c+2, strictly less than R. Ordinary integer multiplication therefore
performs the unsaturated convolution without exponent carry. Reduction modulo
B^G, G=(c+1)(2c+3)^a, discards the high active degrees. A single coefficient
scan then maps earlier digits d to min(d,c+1) and adds their signed coefficients.
Repack the result. Existing `OwnershipQuotient.project_add` is the algebraic
identity to reuse; no new ownership principle is required.

The dense quotient has M=(c+1)(c+2)^a cells. Thus G/M<2^a for a>0, and G=M for
a=0. More directly G <= 2^a M for every axis. The product now has one
integer multiplication plus a guard-digit fold instead of M^2 explicit
coefficient pairs. The guard scan is not free; a bit-level implementation must
also account for digit access, accumulation, packing and scratch storage.

## Signed coefficient safety

Choose B=2^b and H=B/2 with H strictly greater than a bound on the unsigned
coefficient mass of every intermediate (including the raw convolution and
folded result). Addition uses the sum of masses; multiplication uses the
product; negation does not increase mass. Projection and truncation cannot
increase mass. Use the existing mass lemmas and derive bounds for the actual
assignment and cluster folds, not just the final polynomial.

If z is the packed residue, compute

    u = (z + H * sum_{i=0}^{G-1} B^i) mod B^G.

The base-B digits of u equal coefficient_i+H: these lie strictly between 0
and B, with no cross-digit borrow or carry. Subtract H to recover signed
coefficients. This also handles negative products and cancellations without
two separate positive/negative polynomial representations.

## Reproducible differential experiment

Run `node experiments/packed-integer-contraction.mjs`. The deterministic suite
compares both candidates coefficient by coefficient with a direct sparse
product, including duplicate terms, cancellation, negative coefficients,
zero factors, non-first-axis ownership, and widths two through four.

Observed on the committed suite:
- 1,003 input products, 3,041 axis contractions;
- 539,269 exact-prefix coefficient comparisons;
- 500,365 guarded-quotient coefficient comparisons;
- 587 nonzero owner readouts beyond axis zero;
- worst prefix-to-original cell ratio 274.625;
- worst guarded-to-original cell ratio 5.832.

These are polynomial-level differential tests, not complete GIR/CNF benchmarks,
a complexity measurement, or Lean verification. JS BigInt is an experiment,
not the finite-stack compiler. The guarded variant is preferred because it
has a much tighter layout bound independent of the global degree.

## Qualification gates

1. Kernel-check the fixed-width evaluation identities in
   `GIR/Algebra/PackedInteger.lean`. Prove rank injectivity on admitted
   digits, signed digit recovery, the guard product/fold equality, and
   projection compatibility. The existing unqualified `Interpretation`
   interface cannot directly express width-dependent evaluation; reuse
   the quotient relation or establish a width-restricted interpretation.
2. Instantiate the common contraction and prove the same signed readout,
   including local checks and complete assignment sums. Preserve the
   original sparse reference as a proof specification.
3. Replace explicit dense-pair loops in the actual typed executable with
   the guarded backend, including constructive compiler witnesses.
   Certify the complete cost of shifts/powers, bit packing, multiplication,
   digit fold and live storage. Reuse the scheduled support and signed-mass
   envelopes; do not infer machine cost from the single BigInt operation.
4. Compare compiled time, peak space, proof complexity and execution on
   identical GIR leaves, including cases owned by non-first axes.
5. Only then remove superseded dense-pair/convolution proofs and merge a
   replacement into the acceptance path. Maintain the frozen final theorem.
