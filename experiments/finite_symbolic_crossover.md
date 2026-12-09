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
