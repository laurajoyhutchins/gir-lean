# Coupled schedule: explicit principal rate and unresolved costs

This is a mathematical derivation from pinned source definitions, not a kernel theorem or machine-time result. The schedule is selected once from the original ambient variable count n, never independently from the terminal size N.

## Parameters

s = max(3, log2(log2(n+2))), with both logarithms rounded down to natural numbers;
sigma = 1/s; M = SparseBudget.chooseM 3 1 s (positive numerator);
r = s^5; a = 1; b = g = r; q = 4*b;
k = universalK q = 64*q^2*(q.log2+1);
d = universalD a q = k - a*k/q - 1.
For the large-instance branch, cap = floor(3*a*N/b).
All simple inequalities a>0, 2*a<b and g>=2 hold since s>=3.
The existing chooseForSigma_reciprocal identifies M with the rational-rate threshold, and chooseForSigma_sharp gives M=O(s log s), with a constant fixed at width three.

## Exact terminal size boundary

SAT.occurrences counts clauses containing a variable, not literal slots. Use the per-polarity degree inequality already embedded in SparseBudget.leaf_occurrences_le, sum over the 2*n literals, and use duplicate-free raw clauses and duplicate-free clause sets to identify literal mass with the actual reduction allocation. GIR/SAT/Sparsification/Density.lean contains this previously kernel-verified adaptation. The native Valid invariant supplies these premises once its bridge is instantiated. Unused ambient variables require the separate multiplicity factor, and empty clauses/formulas must be treated exactly.

## Principal combinatorial rate

For a valid reduced graph with N variables and E<=3*N incidences:
* Prepared advice and gamma have at most 2^(a*N/b) choices each on the padded branch, if the concrete domain product is bounded by its encoded width. The relevant width lemma is place_advice_packet_budget; packetWidth k=2*k+1.
* Cluster variables are bounded by N/g + g^(2*k) (or the weaker schemeSlack bound).
* The number of bounded incidence masks is sum_{j<=floor(3*N/r)} choose(E,j). Use the recovered BranchTree.choose_le_rpow_real with D=3*N, q=3*N/r and monotonicity in the upper binomial argument. For N>0 this gives (floor(3*N/r)+1)*(4*r)^(3*N/r). N=0 is separate. A coarse E^cap bound introduces an unacceptable log N.
* The two nested foldChoices, foldMasks, and cluster assignment loop therefore suggest principal rate (3+3*log2(4*r))/r per reduced variable. The recursive prefix work must be charged: at most (number of positions+1) times the leaf count for nonempty Cartesian domains, and likewise for bounded masks because all prefixes extend by zeros. This is not yet a formal cost theorem.

With the density multiplier 4*M^2, the combined principal coefficient is 1/s + O(log^3(s)/s^3). Constants must be uniform in r; fixed-parameter O notation alone is insufficient.

## Growing construction and padding

Let K=g^(2*k), L=databaseSizeRun k <= 2^(2*k), P=paddingThreshold g k=3*K+3*K^2*(1+K+K^2+K^3)+K^2*L. Then log2 K=O(s^10 log^2 s)=o(log n) and P=n^o(1), since log n grows exponentially in s. The small-N direct branch may use exponential cluster enumeration in N, but N<P implies its exponent is n^o(1). On the padded branch, the additive cluster slack P+K is also n^o(1). These growth arguments do not by themselves charge actual construction.

For an exponent vector of length 2*k, with each coordinate <=E, a duplicate-free sparse polynomial has support <=(E+1)^(2*k). Even a fixed power of this bound has log2 cost O(k log(E+1))=o(n) for E=O(M^2*n). Prove the coordinate and uniqueness invariants for every intermediate product, not just its output. Bound the l1 coefficient mass through signed folds, factor products, cluster sums and the outer accumulator; then charge bit addition, multiplication, comparisons, indexing, allocation and memory using the actual representations. The current words-based cluster loop may materialize the assignment list; do not claim small-space streaming without a refinement proof.

## Outstanding uniform time obligations

A sufficient target is a bound by a fixed polynomial in input length and N, times 2^(N*(3+3*log2(4*r))/r + O(P + k*log(N+2) + poly(k,log r))), with fixed coefficients/exponents and a separately accounted parameter-search and normalized traversal cost. This is a proposed shape, not an established upper bound. In particular no proof currently excludes an exponential-in-k parameter overhead in the exponent itself. The actual enumeration, signed polynomial arithmetic, data encoding, leaf contract, and finite-machine composition remain mandatory.

Use T(n,ell) = poly(ell)*2^o(n) for arbitrary raw input length ell, or explicitly bound the input length by a polynomial in n after deduplication. Reading arbitrarily repeated clauses cannot be omitted.

Source files: GIR/Counting/Algorithm.lean, GIR/SAT/Reduction.lean, GIR/Results/BoundedOccurrence.lean, and the pinned upstream declarations in the recovery and operational audits.

## Candidate integer batch rate

UniformBatchRate derives an integer-rounded bound from the existing mask estimate, including zero incidence width and the direct cap-zero branch, and uses actual scheduled advice cardinality and axis width. The same ambient n selects r=s^5 for every terminal N, under N<=C*s^4*n with a fixed density constant C. The batch exponent is dominated by floor(n*23*C*s^4*(1+log2 s)/s^5)+1, whose sublinearity is already qualified in UniformGrowth. The candidate proof requires CI. It does not establish the density envelope itself, the polynomial prefactors, support and coefficient envelopes, or the cost of generating any batch. No raw-input complexity claim.

Synchronized with #117 at 2f278cb534771971a022c851b589b6439aadfe6f; exact proof blob unchanged, replay required.

## Actual terminal density

Candidate UniformTerminalDensity reuses SparseBudget.choose_encoding_bounds at width three to derive one fixed K with M<=K*s^2. Existing reduction_size_le then yields N<=4*K^2*s^4*n for actual admitted duplicate-free terminal raw formulas, discharging the density hypothesis in uniform_batch_rate. The proof does not yet establish the normalized raw machine admission or uniform per-batch production cost. Focused replay required.

Staged exact rate and terminal density source blobs with the admitted count program and six multiplicity modules on a22509d72165f1574d1af584616069a3b4a855ae. Combined replay required.
