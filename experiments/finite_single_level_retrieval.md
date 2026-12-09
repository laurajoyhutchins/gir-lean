# Single-level robust retrieval and smaller feasible blocks

Independent mathematical and executable experiment based on the
disjointness hints of Mazor and Pass (ECCC TR26-347). We retain the
constant-weight address family, but replace its redundant prefix of
hint levels with a single level. This permits smaller feasible
retrieval dimensions; it is not an alternative address family or
a new total operational complexity theorem.

## Single-level identity

Let u=2k, S,T be k-subsets, and let

    h_U = sum_{T: T intersect U = empty} x_T.

For every U of size j<=r<k,

    sum_{V superset U, |V|=r} h_V = binomial(k-j,r-j) h_U.

Indeed each slot T disjoint from U has exactly binomial(k-j,r-j)
extensions V in its k-element complement. A slot intersecting U
has none. This identity holds for arbitrary integer slot values,
for zero-padded occupied subsets, and for any partial side of a
split block. Thus all lower hints are determined by the r-level
hints. This does not assert a lower bound on the necessary advice.

Let D be the least common multiple of binomial(k-j,r-j) for
0<=j<=r. Multiplying the original alternating hint sum by D
and collecting coefficients of each r-level hint gives

    D x_S = sum_{|V|=r} a_{|S intersect V|} h_V
            + D sum_T mu(S,T) x_T,

    a_m = sum_{j=0}^m (-1)^j binomial(m,j)
                         D / binomial(k-j,r-j).

Here mu is the original signed direct coefficient; its support
and geographic locality are unchanged. This is a coefficientwise
integer identity, including for arbitrary occupied subsets.
The a_m can also be constructed with the recurrence

    a_0 = D / binomial(k,r),
    a_{m+1} = -(k-r+m) a_m / (r-m),  0<=m<r.

For a proof, factor out 1/binomial(k,r) and apply the terminating
Chu-Vandermonde binomial identity to the alternating sum
with falling-factorial ratio (k)_j/(r)_j. Equivalently,
the resulting ratio is (-1)^m rising(k-r,m)/falling(r,m).
The original integer sum proves exact divisibility in the recurrence.
The prototype checks it explicitly.

For counting, one must adapt the marked polynomial factors to use
scaled retrieval values: use D-y for a positive literal's
unsatisfied factor and y for a negative literal, where y is the
scaled retrieval polynomial. For a clause of width ell, use
D^ell minus the product of its scaled unsatisfied factors.
Every clause factor is then D^ell times the corresponding rational
decoder factor; their product scales by D^M, where M is the total
incidence count. The final exact division by D^M must be proved,
including for signed intermediate contractions, split advice,
ownership and off-image advice candidates. On actual Boolean
assignments the scaled product has the required value directly.
For arbitrary candidate hints the scaled decoder remains a defined
integer linear expression; no division-by-hint or integrality
test is needed. The existing generic integer SchemeValid interface
does not yet accept this scaled identity. Either generalize it
or prove a rational marked reference and integer-scaled refinement.
Do not claim current executable correctness from this algebra alone.

## Smaller exact packet

Only H=binomial(2k,r) hint coordinates are needed. Each is a
Boolean sum bounded above by binomial(2k-r,k), even for the full
block; partial side values obey the same bound. Use

    w = ceil(log2(binomial(2k-r,k)+1)),
    B_single = w binomial(2k,r).

The exact packet width is the bit length of the maximum hint.
This replaces (2k+1) sum_{j<=r} binomial(2k,j) in the existing
symbolic orbit certificate. Occupied hints can be narrowed further,
but no such instance-dependent savings are assumed here.
The split-advice representation is still a sum of integer hint
vectors with the same two-local support. The arithmetic cost
of scaled coefficients, their generation, and the final exact
division is not included in the assignment-visit envelope.

The LCM D is finite and effectively constructible; its bit length
is bounded by 1+k(r+1) using the product of its divisors, but this
does not bound the total operational cost. At the best tested
configuration its actual bit length was 7994 (Python math.lcm).

## Symbolic search

The previous orbit allocation bound applies unchanged to the new
packet width. The rate is

    alpha = 6q/(q-1) B_single/L + 3 H2(t/k) + 1/g,

where t=k-r-1, L=binomial(2k,k). Use exact rational entropy
rounding and the exact threshold inequality from the orbit
certificate. Approximate SciPy log-binomial arithmetic screened
k=1000..18000 in steps of 16, t/k in [0.012,0.11] (rounded integer
endpoints), q in {4,8,16,32,64,128,256,1024}, and the first
approximately feasible g<=64. A finer search near the leading
k regions examined every integer in [5500,5569], [5180,5249],
and [4940,5009]. Exact Python integer and Fraction checks evaluated
the seven leading selected (k,t,g) tuples with q in
{32,64,128,256,1024}; these are also the JavaScript sweep grid.

| k | t | g | q | rate upper (approx.) | sufficient exponent e |
|---:|---:|---:|---:|---:|---:|
| 5555 | 267 | 7 | 256 | 0.999985065344 | 64566 |
| 5555 | 267 | 7 | 1024 | 0.999918365977 | 64568 |
| 5229 | 258 | 8 | 256 | 0.999990608380 | 64572 |
| 5556 | 266 | 7 | 256 | 0.999969906128 | 64577 |
| 5230 | 258 | 8 | 128 | 0.999982665414 | 64581 |
| 5560 | 266 | 7 | 64 | 0.999904580394 | 64618 |

Best sufficient n>=2^64566 (about 10^19436.30), versus the previous
orbit threshold 2^87492. This is not a necessary threshold or a
global optimum. At k=5555,r=5287, the advice packet has width 1563
rather than 11111; its total bit count is about 74.665 times smaller
than the old prefix packet at these same parameters. The packet
fraction is approximately 0.00377594 versus 0.28192990. The block
capacity drops from 2^14164.78 at the previous best configuration to
2^11102.95, a factor of about 2^3061.82. No full slot family or hint
vector is materialized for these symbolic calculations.

    node experiments/finite_single_level_crossover.mjs --test
    node experiments/finite_single_level_crossover.mjs 5555 267 7 256
    node experiments/finite_single_level_crossover.mjs --sweep

## Constraints on alternative binary address families

If a retrieval scheme over a family Q of binary masks permits a
direct read only at Hamming distance at least d, any subset I of
Q whose pairwise distances are less than d requires at least |I|
bits of advice in the worst case. Fix all slots outside I to zero.
Every target in I must recover its bit from advice and these fixed
outside values, so advice distinguishes all 2^|I| assignments.
This applies even to nonlinear advice, without assuming a
linear factorization. For radius a=floor((d-1)/2), average the
intersection of Q with radius-a Hamming balls over all 2^u
centers. Some intersection has size at least

    |Q| 2^(-u) sum_{j=0}^a binomial(u,j).

Consequently arbitrary families cannot evade all advice/locality
trade-offs simply by choosing fewer addresses. This lower bound
does not establish optimality of the constant-weight construction
or rule out a significantly smaller feasible family.

## Verification boundary

The helper was executed on its function definitions before
serialization: 15 parameter cases, 338396 exact slot-pair identity
checks, and 5384 occupied Boolean recovery checks, with split and
packet bounds also checked. The faster recurrence was independently
compared against the alternating sum for 4960 coefficients.
The symbolic threshold calculations used exact Python integers
and Fractions. The integrated Node CLI and Lean refinement remain
unqualified; no end-to-end counting benchmark was performed.
The new construction is not yet part of the Lean counting engine.
The next task is to qualify the scaled counting identity and
operational resource envelope, and investigate genuinely smaller
address families against the stated advice lower bound.
