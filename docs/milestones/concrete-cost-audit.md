# Concrete parameter and bit-cost audit

Status: static source audit and candidate mathematical bounds, not a kernel-checked cost theorem. Audited PR #8 head bb46dbd3eceffe96a5a8b8d830ab44cff711533b. No executable definitions or theorem contracts are changed.

## Domain and parameters

Let N be the bounded-occurrence leaf variable count, E the number of incidences (E <= 3N by validGraph), M the number of rows, and I the explicit input encoding length. M is not necessarily O(N): empty clauses are permitted. Charge input reading and repeated row scans polynomially in I, N, M; do not assume an implicit sparse representation of an arbitrarily large free-variable universe. For an ordinary 3-CNF reduction, N is the original occurrence count, not original variable count.

Set delta=a/b, k=universalK(4b)=64(4b)^2(floor(log2(4b))+1), u=2k, d=k-floor(ak/(4b))-1, cap=floor(3aN/b), K=g^u, L=binom(u,k). The threshold P=3K+3K^2(1+K+K^2+K^3)+K^2 L. For g>=2, L<=2^u<=K and P=Theta(K^5), with absolute constants. The additive balance slack C=P+K is also Theta(K^5).

## Static ledger (candidate bounds to prove on actual executable and machine)

| Code | Count / conservative bound | Qualification needed |
| --- | --- | --- |
| Embedding.place, copies, placementOK, balanceOK, globalBudgetOK | repeated list prefix scans, pair comparisons, occupied grouping, exact arithmetic and statsRun | polynomial in N,M,u,log g, with absolute degree; no proof-only addressUniverse/typeUniverse/copyUniverse on runtime path |
| hintKeys u d | materializes all 2^u masks before filtering | charge O(poly(u)2^u), not merely count of accepted keys |
| prepare | sum over occupied blocks of squared block sizes, <= E^2; signedFold visits at most 2^k subsets per pair | charge list indexing, coefficient arithmetic, mask traversal |
| hintDomains, unpack | B occupied blocks, H keys; each block b has H domains of size |b|+1 | materialized size <= H(E+B), each value <= L |
| foldChoices eta and gamma | A^2, A=product_b (|b|+1)^H | globalBudgetOK gives B H (2k+1)<=delta N and |b|<=L<=2^(2k); hence A<=2^(delta N), including invalid advice and partial advice |
| foldMasks | at most sum_{j<=cap} binom(E,j) <= 2^(3N H_2(delta)) for delta<=1/2 | charge recursion prefix work O((E+1) times leaf count), including reverse and zip |
| schemeClusterSum | at most g 2^(N/g+K) local assignments per axis, mask and advice pair on admitted branch | words materializes assignments; no product of cluster assignment counts in executable, but charge each allocation |
| schemeLinearPart, localChecks, adviceConstant | linear list searches, repeated hintVector scans, signedFold, linear key lookup | polynomial in N,M,u times 2^O(u), not unit cost |
| Polynomial.mul / insertTerm | support S=(E+1)^u; <= S^2 pair products, each insertion scans <= S terms | prove intermediate degree bound from disjoint incidence accounting; conservative O(S^3 poly(u,bitlength)) |
| product / add / neg / owner | fold products and linear scans, accumulation and filtering | include intermediate support and zero cancellation, not only final surviving owner coefficients |
| signed Int values | see norm argument below | exact bit operations; no unit-cost unbounded integers |
| Scheduled.scheduledRun | direct branch places all variables in cluster 0 for N<P | at least 2^N assignment enumeration in direct branch; prove eventual admitted branch or explicitly separate bounded-size fallback |

Sources: GIR/Counting/{Algorithm,GeographicCount,Scheduled}.lean, GIR/Geography/{Embedding,PlacementAdmission,Prepared,PreparedView,SmallInstance,UnifiedScheme}.lean, GIR/Algebra/Polynomial.lean, GIR/RobustRetrieval/{AdviceBound,Binomial,Linear,RobustRetrieval,RobustRetrievalTable}.lean. statsRun, not exponential Pascal binom, is used in runtime budget and unranking paths inspected.

## Signed arithmetic candidate invariant

For each occupied block, |b|<=L<=2^u, every hint coordinate is in [0,|b|], and every signedFold coefficient has absolute value <=2^k. The decoder's advice constant and sum of retrieval term absolute values are each bounded by 2^k L. Thus a conservative bound F=4*2^k*(L+1)+4 bounds the l1 norm of any single local literal or remote factor (including 1-l). A nonempty clause's norm is bounded by 2 F^(row width); an empty clause is exactly zero. Products have submultiplicative l1 norm, partial sums are bounded by sums of absolute norms, and the disjoint incidence split charges each incidence at most once per assignment. A cluster sum adds at most 2^(cluster size) such products. Across all clusters use the sum of cluster sizes N and at most E nonempty rows, giving norm <=2^N (2F)^E. The same envelope bounds intermediate coefficient accumulation if partial products and insertions are accounted for by absolute summands; empty rows can be charged separately as polynomial work. The outer scalar sum adds at most u A^2 J contributions, J the bounded mask count. Consequently a candidate bound on integer bit lengths is O((k+1)E+N+log(u+1)+log A+log J), plus small index and input-size overhead. This is not inferred from final output cancellation. Formalize for malformed advice as well as honest advice.

## Explicit slow schedule alternative to restart uniformization

Candidate q(N)=max(3, floor(log2(floor(log2(N+2))))), a=1, b=g=q. This is computable using Nat.log2 and avoids needing a rate-dependent external program. For N tending to infinity:
- q tends to infinity, k=O(q^2 log q).
- log2 K=O(q^2 (log q)^2)=o(log N), so K and P and C are N^o(1); N>=P eventually.
- 2^O(u)=N^o(1); log2 S=u log2(E+1)=o(N), so cubic sparse support is still subexponential.
- Advice/mask/cluster exponent is (2/q + 3 H_2(1/q) + 1/q)N plus K, which is o(N).
- With an absolute-degree polynomial overhead in I,N,M and a bound on actual bit operations, all the listed factors yield a single leaf algorithm with time 2^o(N) times a fixed polynomial in explicit input length (subject to the encoding of N). The finite initial N range can be absorbed in a constant for the asymptotic bound, but cannot be called practically fast.

Sufficient target (not yet proved): T <= (I+N+M+2)^c 2^(c u) poly(g,u,log K) S^c * u*g*A^2*J*2^(N/g+K+1), for a universal c (enlarging it to cover the fixed operational model). Prove a separate bound for directRun, including its repeated width loop. If a machine simulation incurs polynomial overhead with absolute exponent, the o(N) property is retained. Do not replace this with a free cost oracle. If the slow schedule is not accepted, retain the documented restart method and prove its actual metering/cleanup/compiler overhead.

At q=3, k=36864 and u=73728; P>3*3^(5u)>2^584000. This schedule is theoretical, not a practical algorithm. Fixed-rate witnesses are also theoretical.

## Critical gates

1. No fixed-rate theorem alone proves uniform subexponential runtime. Either prove the explicit schedule above or implement and verify budgeted restart.
2. No width-3 ETH consequence without disjoint counting sparsification: GIR/SAT/Reduction.reduce sets N to total literal occurrences, potentially cubic in original n even after deduplication. Establish exact count composition and branch/density/bit bounds with rate conversion. Do not multiply a fixed leaf rate by an uncontrolled density constant.
3. Attach bounds to the exact successful executable and a finite-alphabet operational model; Option.some/nonnegativity is not exactness. Independent coefficient and cluster correctness milestones remain necessary.
4. Prove all prefix and intermediate bounds, including association-list allocation/copying, arbitrary-size integer operations, indexing, and the materialized words and hintKeys lists. Check no proof-only enumerator leaks into runtime.
5. Clarify input encoding and early empty-clause handling; validGraph permits arbitrarily many empty rows, so input-size polynomial factors cannot be silently expressed solely in N. Account for unused-variable multiplier and output length.

No demonstrated fatal lower bound for the admitted bounded-occurrence engine was found in the inspected paths. The full theorem remains open. No Lean kernel or machine-cost replay was performed for this document.
