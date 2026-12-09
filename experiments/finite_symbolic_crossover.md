# Symbolic finite enumeration crossover

This independent experiment follows Mazor and Pass (ECCC TR26-347) and
GIR's retrieval/complexity blueprint. It gives explicit sufficient
thresholds for the assignment-visit envelope of a generalized
fixed-parameter geographic construction on degree-three instances.
It is not a crossover measurement, an operational bit-cost theorem,
or a proof for arbitrary raw CNF input. The current Lean schedule
has not been changed.

## Decouple retrieval budgets

Take integers k>=1, 0<=t<=k/2, t<k, r=k-1-t, u=2k, g>=2,
K=g^u, L=binomial(2k,k), and

    B=(2k+1) sum_{j=0}^r binomial(2k,j),
    b=B/L, tau=t/k.

The constant-weight retrieval identity holds for arbitrary r in this
range. Its nonzero direct coefficients have geographic mismatch degree
at most 2t, by the swap lemma. Thus the marker cutoff can be chosen
as ceil(3n*tau), meeting the stronger admitted degree bound, with M<=3n.
This is a prospective generalization of the scheduled interface; it
does not require the particular scheduled k or couple b to tau.

For the blueprint's placement threshold C0, the occupied block count
satisfies R L <= 3n+C0. Full and split advice domains each fit RB bits.
Thus their product is bounded by

    2^(6 b n + 2 b C0).

This uses the actual packet-to-capacity ratio rather than rounding it
up to the same global delta that controls locality. The selection count
is at most (3n+1) 2^(3n H2(tau)). To see this, extend masks by zeros to
length 3n; the prefix through floor(3n*tau) satisfies the binomial
entropy bound, and adding one more weight level increases it by at
most a factor 3n+1 (each added subset has a predecessor). The
tau=0 case also satisfies the bound.

The usual radix cycle gives cluster size <= n/g+K. Hence for n>=C0,

    V <= (u g)(3n+1)
          2^[(6b+3H2(tau)+1/g)n + 2b C0 + K].

This is an assignment-visit envelope, not an estimate of the actual
number of visits, and does not include the cost of each visit.

## Two proposed placement refinements

The original C0 is

    3K + 3K^2(1+K+K^2+K^3) + K^2 L.

For a fixed variable address v, the sum of multiplicities of v over
all multiset predicate types of sizes d=1,2,3 is

    W = 1 + (K+1) + binomial(K+2,2).

Indeed, removing one occurrence of v gives a multiset of size d-1;
equivalently count each type once for every occurrence by summing
the counts of types containing at least j copies of v for j>=1.
The hockey-stick identity gives binomial(K+d-1,d-1).
This also handles repeated addresses in the same predicate.

Using the blueprint's cyclic type balance directly therefore gives

    K P(v,w) <= 3 ceil(n/K) + W,
    R L <= 3n + C0',
    C0' = 3K + K^2 W + K^2 L.

The leading type-padding term drops from order K^5 to K^4. This is a
sufficient envelope, not a necessary lower bound on the placement size.

A balanced radix cycle can additionally shear each other digit by the
least significant digit modulo g. The shear is bijective, so full
address and type balance are unchanged. In every consecutive complete
group of g indices starting at a multiple of g, the low digit traverses
all colors and other original digits are fixed. Every sheared axis
therefore traverses all colors once. The final partial group contributes
at most one extra variable to each color. Consequently cluster size is
at most ceil(n/g), so the additive cluster slack can be replaced by 1.

Both refinements need formal admission/correspondence work before
using them as qualified bounds for Lean.

## Exact sufficient threshold

The code computes h=ceil(log2(k^k / (t^t (k-t)^(k-t)))) by integer
comparisons (h=0 if t=0). Then H2(t/k)<=h/k, with rounding error less
than 1/k. Use the rational upper rate a=6B/L+3h/k+1/g and margin
m=1-a. Reject m<=0 (this bound fails to certify an improvement;
it does not prove that the actual algorithm is slower).

Let C denote C0 or C0', and S=K or 1, respectively. Define

    O = ceil(2B C/L) + S + ceil(log2(u g)).

Choose the least dyadic exponent e>=max(1,ceil(log2(C))) satisfying

    m 2^e > O + e + 3 + c + d(e+2).

Here c,d are optional nonnegative integers representing an assumed
extra multiplier 2^c (n+2)^d, defaulting to zero. For
2^(e+j)<=n<2^(e+j+1), log2(3n+1)<=e+j+3 and
log2(n+2)<=e+j+2. The left hand side of the strict inequality at least
doubles per j, while the right grows linearly by 1+d, so the
inequality persists. Thus the explicit envelope times that optional
multiplier is strictly below 2^n for every n>=2^e.

All decisions use exact integer arithmetic. Displayed logarithms
are approximate. The multiplier is hypothetical, not an established
bound for the missing operational cost. A total-time comparison
would additionally need to include preparation, input/output,
arithmetic, polynomial support, schedule/search, reductions, and
a common reference machine cost.

## Reproduce

```sh
node experiments/finite_symbolic_crossover.mjs --test
node experiments/finite_symbolic_crossover.mjs --sweep
node experiments/finite_symbolic_crossover.mjs 7168 356 8
```

The sweep uses a selected grid of 16 (k,t) pairs chosen by approximate
rate screening, and the first exact rate-feasible g<=64 and up to two
larger g values per pair. This is not a global optimization or a
necessary threshold. The smallest sufficient dyadic exponents in
this grid were:

| k | g | r | rate upper | standard e | refined e |
|---:|---:|---:|---:|---:|---:|
| 6144 | 13 | 5817 | 0.994401 | 227357 | 181884 |
| 7168 | 8 | 6811 | 0.996723 | 215043 | 172032 |
| 8192 | 7 | 7808 | 0.976460 | 229981 | 183982 |
| 11264 | 4 | 10807 | 0.998686 | 225284 | 180225 |
| 16384 | 3 | 15822 | 0.991396 | 259682 | 207744 |
| 32768 | 3 | 31948 | 0.848885 | 519363 | 415488 |

Best tested refined threshold: n>=2^172032 (approximately
10^51786.79). Here log2(K)=43008, log2(L)=14328.77055,
B/L approximately 0.00277881249, and t/k approximately 0.04966518.
The original placement envelope with the same decoupled rate gives
n>=2^215043. These are sufficient thresholds, not a measured
crossover, not lower bounds, and not an assertion about practical
performance. Their ratio illustrates the scale of the type-padding
overestimate. No address space, slots, hint tuples or assignments
are materialized in the symbolic experiment.

The helper tests passed on the function definitions used for
serialization: integer log minimality over ratios 1<=b<=a<=100,
entropy rounding for small k,t, exhaustive weighted type counts
for K<=8, and exact dyadic inequalities through ten doublings on
a representative configuration with hypothetical overhead.
The sweep executed on the same definitions. Node CLI and Lean
qualification remain pending.

## Direct incidence-load balancing (third placement envelope)

The preceding type-count term is not intrinsic to the retrieval
identity. Use balanced variable addresses as before, and write
A[v,i] for the multiplicity of variable address v in predicate i.
Each column has nonnegative integer entries summing to at most three.
We need only balance the row loads over predicate addresses.

For a split of q colors into p and q-p colors, start each predicate
coordinate at p/q. While fractional coordinates remain, preserve the
row sums for rows whose total fractional multiplicity is greater
than three. If F is the number of fractional coordinates, these
rows number strictly less than F, since the total fractional
multiplicity over all rows is at most 3F. Therefore a nonzero rational
null direction exists. Move along it until a fractional coordinate
hits zero or one. Integral coordinates never move. A row that is
no longer preserved has at most three units of fractional weight
remaining, so its eventual rounding error relative to the initial
fractional row sum is at most three. The same holds for a row never
preserved. This proves a constructive weighted split discrepancy
bound, including repeated incidences.

Recursively split the color ranges as evenly as possible. The error
at each step is the inherited error multiplied by that child's
fraction of colors plus an error of magnitude at most three.
Each fraction is at most 2/3, or exactly 1/2 when the original
K is a power of two. Hence each final row/color load differs from
its global row average by at most D=9, or D=6 for power-of-two K.
No predicate-type count enters this argument. Empty predicate
sets can be skipped. No constraint in the two-local retrieval
argument requires the original type-cyclic predicate placement
once the requisite incidence-pair capacity has been proved.

Since each variable-address population is at most ceil(n/K)
and variable incidence degree is at most three,

    P(v,w) <= 3 ceil(n/K)/K + D
    RL <= 3n + C_direct
    C_direct = 3K + K^2 (D+L).

Use the same collision-free block construction, advice fraction,
marker cutoff, balanced cluster slack 1, and rational rate as
in the preceding certificate. The K^4 term is eliminated entirely.
The residual K^2 L term is the full-block allocation padding,
not a lower bound on the actual occupied-block cost.

The alternative simpler greedy allocator assigns a predicate to a
color where all its incident rows remain below ceil(3 rowTotal/K)+2.
For each row, a forbidden color already has load at least
ceil(3 rowTotal/K), and fewer than K/3 colors can be forbidden
before placing this predicate. At most three distinct rows are
affected, so some color is available. This proves a weaker leading
capacity bound 9n rather than 3n; its crossover rate is not
certified by the direct-load certificate.

The new reference implementation uses exact BigInt fraction
arithmetic and an integer nullspace computation. It explicitly
checks directions, rounding discrepancies and final loads.
It is deliberately dense and has a step cap. Its preparation
cost and denominator/temporary widths have not been qualified.
The estimator now accepts JSON search option
`"placements":["type","load","greedy"]`; the default remains type.
The load option has a configurable predicate cap (default 256)
and assigns distinct colors directly when K >= predicate count.
Neither alternative has been integrated into the Lean counter.
The symbolic certificate specifically assumes load balancing plus
the balanced shear address ordering.

### Threshold results

An independent Python BigInt calculation checked all 45 previously
rate-feasible configurations and a finer approximate screen with
24 exact finalist checks. The finer screen used k=3000..24000
in steps of 32, t/k in approximately [0.015,0.085],
g<=64, and integer k refinements within 64 below / 32 above
the best coarse candidate for each g<=32. Approximate binomial
CDFs and entropy only selected candidates; final feasibility and
threshold decisions were exact. The eight leading approximate
candidates were added to the reproducible JavaScript sweep grid.

| configuration | rate upper | sufficient exponent e for n>=2^e |
|---|---:|---:|
| previous standard placement, k=7168,t=356,g=8 | 0.9967230982 | 215043 |
| previous weighted-type placement, same configuration | 0.9967230982 | 172032 |
| direct load placement, same configuration | 0.9967230982 | 100346 |
| direct load, k=7086,t=353,g=8 | 0.9999753426 | 99205 |
| direct load, k=7087,t=353,g=8 | 0.9999045693 | 99217 |
| direct load, k=6761,t=345,g=9 | 0.9999536195 | 99250 |

The best finer-screen threshold is 2^99205, approximately 10^29863.68.
Its margin is very small; it is a bound for local assignment visits
and cannot establish a full-time crossover. It is not globally optimal.
The baseline grid threshold improves by a factor 2^71686
at identical parameters. The extra improvement comes from tuning
k,t,g near the rate boundary, not from a different counting algorithm.

```sh
node experiments/finite_symbolic_crossover.mjs 7086 353 8
node experiments/finite_parameter_optimizer.mjs --test
```

The direct-load rounding helper was tested in a JavaScript runtime
before serialization: 240 weighted incidence fixtures, 2,851
rounding steps, including repeated variable addresses and
non-power-of-two color counts. The largest observed denominator
had five bits; this is not a universal denominator bound.
The Python threshold calculation checked exact inequalities.
The integrated Node modules and Lean statements have not been
qualified. The next priority is the remaining allocation padding
and actual preparation/operational resource bounds, not further
micro-tuning near a vanishing rate margin.
