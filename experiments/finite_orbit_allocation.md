# Swap-orbit retrieval templates

Independent mathematical and executable experiment following Mazor and
Pass (ECCC TR26-347) and the geographic retrieval blueprint. This
replaces the full ordered-pair padding factor with a smaller template
family. It does not remove the full constant-weight capacity itself.
No Lean or total operational bit-cost qualification is claimed.

## Coordinatewise swap orbits

Put u=2k, K=g^u and L=binomial(u,k). For an endpoint pair (v,w),
its orbit is specified by the coordinatewise unordered color pairs,
allowing equal colors. If exactly d coordinates have distinct
colors, there are N=2^d orientations in the orbit. There are

    binomial(u,d) g^(u-d) binomial(g,2)^d

such orbits. The total orbit count is W=(g(g+1)/2)^u, and the
sum of N over the orbits is K^2.

Fix an orientation c for the block's ordered labels. For an
endpoint orientation e, the number of constant-weight masks S
whose inverse swap realizes e is

    w_e(c) = binomial(u-d,k-dist(e,c)),

with out-of-range binomials zero. The mask is fixed on the d
distinct-color positions and has the indicated remaining weight.
Consequently each slot decodes to exactly one endpoint orientation,
sum_e w_e(c)=L, and sum_c w_e(c)=L. Every weight is at most
C=2^(u-d).

## Deterministic small family of centers

For an integer q>=2, set epsilon=1/q and
m=2q^2(u+1)^2. There is a multiset of at most m center
orientations such that for every e,

    sum_c w_e(c) >= (1-1/q) m_actual L/N,

where the sum includes multiplicities and m_actual is the actual
family size. If N<=m, simply use every orientation once.

Here is a constructive potential proof for the other case.
Write X_e(c)=w_e(c)/C in [0,1], whose average over uniformly
chosen c is mu=L/2^u>=1/(u+1), by the central binomial maximum.
For a center sequence of length j use the potential

    Phi_j = sum_e product_{i<=j}(1-X_e(c_i)/q).

The average new potential over c is exactly
(1-mu/q) Phi_j. Deterministically select a center minimizing
the new potential, breaking ties by orientation order. The
unnormalized integer potentials are the products of
q C-w_e(c_i), so the choice needs no transcendental arithmetic.
After m steps Phi_m <= N exp(-m mu/q).

For any deficient orientation, sum_i X_e(c_i) is smaller
than (1-1/q)m mu. Concavity of log(1-x/q) implies its
product is at least (1-1/q)^(sum_i X_e(c_i)). The inequality

    -ln(1-z) <= z + z^2/(2(1-z))   (0<z<1)

follows by bounding terms of degree >=2 in the power series.
For z=1/q this gives
z-(1-z)(-ln(1-z))>=z^2/2. Hence the deficient term alone
exceeds the upper bound on Phi_m: the log gap is at least
m mu/(2q^2)-ln N >= u+1-u ln 2 >0. Contradiction.

This is a deterministic finite construction. It may inspect
exponentially many orientations; it is not a practical
template generator at the symbolic parameter values.
Only d (not the color names) enters the center-family
calculation. An implementation can cache by d and generate
templates only for occupied orbits.

## Allocation and padding theorem (written argument)

For each orbit choose a family as above. Each template instance
opens a block with the corresponding ordered labels and all L
constant-weight slots available. Repeated center orientations
are distinguished by template index. For each endpoint pair,
order its available (template index, slot) positions. Place
incidence rank i in position i modulo the number of available
positions, with copy index floor(i/number of positions).
The inverse swap uniquely identifies the endpoint pair,
so this is collision-free even across distinct pairs.

For orbit size N, m_actual templates and maximum pair demand
P, at most m_actual ceil(P/min_available) blocks are needed.
Their padded capacity is at most

    q/(q-1) N P + m_actual L.

Sum over occupied orbits, bound their total orientation count
by K^2 and total templates by M=mW. The direct-load balancing
bound from finite_symbolic_crossover.md gives

    R L <= 3q/(q-1) n + C_orbit,
    C_orbit = ceil(q(3K+D K^2)/(q-1)) + M L,

where D=6 for power-of-two K, otherwise 9. All original
constant-weight recovery, locality and split-support arguments
apply to these blocks; omitted slots are zero. The larger
leading coefficient is an explicit trade-off, not a free
improvement. The old K^2 L padding is replaced by M L.
M can be bounded more tightly by summing min(2^d,m) over
orbit types, but the experiment uses the simpler mW bound.

## Symbolic enumeration envelope

Use b=B/L and tau=(k-r-1)/k as in finite_symbolic_crossover.md.
The new full/split advice exponent is at most
6q/(q-1) b n + 2b C_orbit, so the rate becomes

    alpha = 6q/(q-1) b + 3 H2(tau) + 1/g.

Use the exact rational entropy upper bound of that experiment.
No n>=C_orbit gate is needed for this generalized all-input
allocation: the additive advice term is retained explicitly,
rather than absorbed into a global advice fraction. This
requires a new generalized admission theorem before Lean
integration; it is not an assertion about the existing scheduled
branch. For direct placement at the best compared parameters,
removing the n>=C_direct gate does not change its threshold.

Set O=ceil(2b C_orbit)+1+ceil(log2(u g)). The integer
certificate checks (1-alpha_upper)2^e>O+e+3, with the
optional hypothetical extra overhead terms supported by the
previous experiment. The dyadic growth proof applies unchanged.

## Results and reproduction

    node experiments/finite_orbit_crossover.mjs --test
    node experiments/finite_orbit_crossover.mjs 7086 353 8 1024
    node experiments/finite_orbit_crossover.mjs --sweep

The search grid is the previous 24 (k,t) pairs, q=2,4,...,4096
and the first rate-feasible g<=64 for each triple. An independent
Python exact-integer/Fraction calculation evaluated that grid.
The two leading thresholds and a less tightly tuned example:

| k | t | g | q | rational rate upper (approx.) | sufficient e |
|---:|---:|---:|---:|---:|---:|
| 7086 | 353 | 8 | 1024 | 0.999993010683 | 87492 |
| 7087 | 353 | 8 | 256 | 0.999975645999 | 87498 |
| 7168 | 356 | 8 | 8 | 0.999104937451 | 88483 |

For the best configuration, log2(K)=42516,
log2(L) approximately 14164.78, log2(M) approximately
73316.76, log2(C_orbit) approximately 87481.54.
The previous direct-load threshold at the same k,t,g is
2^99205. The new sufficient threshold is 2^87492
(about 10^26337.72), a reduction factor of 2^11713.
These are sufficient visit-envelope bounds, not necessary
thresholds, measured runtime, or globally optimal parameters.

The small allocation helper was executed on the function
definitions used to serialize it: 72 exact coverage tests
(k<=4, all d, q in {2,4,8}), 60 with fewer centers than the
full orbit, and 60 allocation cases including repeated demands,
inverse swaps and collision/capacity checks. The JavaScript
symbolic helper reproduced three independent Python threshold
fixtures. The Node CLI, preparation bit cost, integrated
counting and Lean statements remain unqualified. The allocator
has explicit small-instance caps and is not integrated into
the previous optimizer.

The remaining obstruction is the M L capacity charge and
the K^2 D incidence discrepancy charge. It is not legitimate
to drop either term without a new capacity/advice bound.
Next investigate smaller retrieval blocks on partially occupied
templates, tighter blockwise packet bounds, and selection
enumeration. In parallel, qualify all new admission arguments
and charge the construction of template families in the
operational cost model.
