# Weighted future-response frontiers

This experiment follows the sufficient-measurement and structured
contraction work. It treats the first owner with cutoff zero, for
which the quotient is the integer ring. It does not implement other
owner axes, change the scheduled Lean engine, or certify uniform
machine complexity.

## Frontier identity

After substituting actual advice and projecting retrieval coefficients,
each literal has an integer linear response l_e(x)=sum_v c[e,v] x_v.
The clause factor is 1 minus the product of unsatisfied-literal
responses (1-l for positive literals, l for negative ones). Compute
these responses using the original alternating disjointness prefix;
if a direct term is local on the first axis it survives and cancels
its corresponding advice coefficient. Otherwise the marker is zero
and only the advice coefficient remains. Merge repeated-variable
coefficients and delete zero entries. This handles coincident block
labels, incomplete blocks and repeated variables.

Deduplicate identical linear forms across factors. Partition the
variables by connected components of the factor supports. Constants
and unused-variable factors are handled separately. This partition
is exact even if some coefficients are signed: disjoint variables
and factors give a product of independent finite sums.

Fix a variable order within one component. A form is live when it
has received at least one processed input and has at least one
clause consumer that has not finished. A factor finishes when all
variables in its forms have been processed. Store the partial
values of live forms, and a signed weight equal to the sum of
products of finished factors for all partial assignments with
those values. Unstarted or identically zero responses have value
zero and need no stored coordinate.

For two histories with the same live response vector, any fixed
completion adds the same future response increments. All unfinished
factors therefore evaluate identically on that completion.
This is a sufficient future-response equivalence certificate.
It need not be the coarsest equivalence, because distinct response
vectors may yield the same products of all future factors.

Each next Boolean variable contributes either zero or its coefficient
column. If m variables have identical columns for EVERY response
in the component, they can be processed together, even if they
were nonadjacent in the original order. Their contribution is h
times that column, with multiplicity binomial(m,h). Process
h=0,...,m, multiply the incoming weight by this multiplicity and
by factors that finish at this step, discard coordinates with no
remaining consumer, and accumulate equal next keys. This gives
the exact weighted recurrence

    F_next(z') += F_old(z) * binomial(m,h) * product(finished factors).

Weights can be negative. Zero entries may be deleted because all
continuations have identical response for that key. An empty final
key gives the signed owned sum. The induction is on processed
batches and applies to arbitrary signed linear response coefficients,
not just Boolean-valued projected retrieval. There is no extra
assignment multiplicity introduced by the quotient.

## Certified coordinate compression

At each stage let R be the scalar matrix of live response rows
restricted to processed coefficient columns (one per batch).
Its attainable partial vectors have the form R h. The tracked
integer row-lattice helper constructs exact matrices

    R = U B, B = V R.

Both identities are checked coefficientwise. Here B has independent
rows over Q, V is tracked using the same unimodular row operations,
and U is recovered by exact pivot division. For a zero-rank matrix
the empty transform is vacuous and R is certified zero.

Encode an actual live vector z by V z. Decode using U. For z=R h,
U V z = U B h = R h = z. Therefore the encoding is injective on
attainable states. It introduces no new mergers, and changes only
the representation of the keys. Decode old keys, add the next
increments and apply the new encoder after finishing clauses.
This allows live coordinate bases to change over time. If the
basis helper refuses its finite preparation caps, retain the
original vector for that stage.

This is different from introducing a separate graph variable per
linear form. The DP retains joint attainable responses and never
enumerates a Cartesian product of independent marginal domains.
It also does not assume that low rank implies a small joint image.

## Experiments

Run:
    node experiments/finite_projected_lattice.mjs
    node experiments/finite_response_frontier.mjs
    node experiments/finite_response_frontier.mjs --occupied
    node experiments/finite_response_frontier.mjs --bench

The tracked row-basis helper passed 300 generated matrix tests
(7,218 matrix entries) with both reconstruction directions.
The frontier helper passed 960 comparisons across 120 generated
signed linear-form CNFs, using both input and greedy orders,
batching enabled/disabled and compression enabled/disabled.
Fifteen reference sums were negative. Separate checks exercise
binomial multiplicity, unused variables and cap refusal.

The occupied-block test passed 400 comparisons, representing
200 axis projections each evaluated with and without coordinate
compression. These include 80 nonzero owned values from targeted
remote-read fixtures. Each projection is compared to the original
alternating disjointness-prefix polynomial reference with that
axis placed first and cutoff zero. No full arbitrary-axis count
is claimed from the new frontier.

Dense fixtures: one fully occupied block with distinct labels,
one positive unary predicate per slot, first axis cutoff zero.
For r=0 the two sides each have a common response equal to the
sum of their Boolean variables. An independent reference is

    (sum_{h=0}^{L/2} binomial(L/2,h) h^(L/2))^2.

The result is the first owned contribution, NOT the full model
count (the full formula has count one).

| k | r | slots | completed weighted transitions | peak stored states |
|---:|---:|---:|---:|---:|
| 3 | 0 | 20 | 22 | 1 |
| 3 | 1 | 20 | 1354 | 108 |
| 4 | 0 | 70 | 72 | 1 |
| 5 | 0 | 252 | 254 | 1 |

The r=0 values match the independent binomial sum; the 252-slot
case gives a 560-digit integer. The 20-slot r=1 value is 19501056,
checked against explicit Boolean enumeration. Its compressed and
uncompressed runs have the same state counts and transitions.
Peak stored response coordinates per key fall from 10 to 5;
peak key cells from 1080 to 540.

For k=4,r=1 and r=2 the run refuses at explicit caps. Use
input order, at most 20,000 states, 300,000 key cells and
200,000 transitions per component. Peak values here include
the first attempted state beyond a cap. They are not a measured
memory high-water mark.

| r | encoding | max key width reached | attempted peak states | transitions before refusal |
|---:|---|---:|---:|---:|
| 1 | plain | 35 | 8572 | 32874 |
| 1 | compressed | 7 | 20001 | 61762 |
| 2 | plain | 34 | 8824 | 25206 |
| 2 | compressed | 15 | 20001 | 52767 |

The compressed r=1 run reaches a width of seven rather than
35 and can explore more states before refusing, but does not
complete. Its peak stored key-cell count at refusal is 140007.
The compressed r=2 run likewise does not complete. These are
measurements of the implemented state exploration, not a lower
bound on the optimal future-response quotient or any other
counter.

## Qualification

All reported tests ran the committed function bodies in a JS
runtime with actual imported functions supplied directly. The
native Node CLI, Lean correspondence and bit-cost model remain
unqualified. The experiments are scoped to first-owner
zero-cutoff scalar responses. Neither arbitrary owner quotient
arithmetic nor adaptive integration with the scheduled fallback
is implemented. The cap counters exclude coefficient bit width,
key encoding and decoding cost, simultaneous old/new tables,
matrix construction and planning work. They do not enforce a
global time or memory limit.

The result is a concrete separation of three issues: sufficient
measurement dimension, exact joint attainable state count, and
the size of a state representation. Rank compression solves
only the last issue when applied to an already exact response
quotient. Future work should exploit symmetries of remaining
response columns and unfinished factor products, and use an
explicit continuation-equivalence checker before merging
additional states. Keep the existing uniform GIR proof track
independent; no new hard 1000-variable count or improved
uniform complexity rate has been established.
