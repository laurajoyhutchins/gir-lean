# Finite GIR optimization: research disposition and integration gates

**Status:** frozen exploratory track; not a replacement counting engine.
This index supersedes the priority recommendations at the ends of the
individual experiment notes. Preserve their positive and negative results
as research evidence. Do not extend the alternative counter architectures
until a canonical-engine bottleneck or a complete resource improvement
justifies the work.

Research snapshot: 152b75c3023161164f54ab1cadabe19605174894.
Canonical main snapshot inspected: 41613b47aa4d8b8a3233569e1db1b505a173600d.
PR #212 is research-only, separate from the uniform operational proof.

## Objective and acceptance

The target is the exact count of arbitrary finite 3-CNF, including unused
variable multiplicity, with a uniform worst-case subexponential bit-time
bound for the SAME executable. The canonical fixed-schedule exactness
qualification is recorded in blueprint/correspondence.md. It does not
establish the remaining operational bound. Keep #8/#12 and their physical
producer/consumer obligations independent of this research branch.

Accept a proposed optimization only if it (a) lowers a complete certified
resource bound, (b) improves a representative end-to-end measurement,
(c) simplifies an actual formal proof, or (d) removes a specifically
identified bottleneck in the canonical executable. A smaller local rank,
candidate table, or isolated owned contribution alone is insufficient.

## Research inventory and disposition

| Research files (under experiments/) | Disposition | Integration condition |
|---|---|---|
| finite_parameter_optimizer, finite_symbolic_crossover, finite_advice_domains | Retain as finite resource diagnostics | Reconcile every loop and arithmetic cost with the actual admitted scheme; no assignment-visit-to-bit-time inference. |
| finite_load_balance, finite_orbit_allocation, finite_orbit_crossover | Deferred placement/allocation candidates | Certified pair loads, collision-free allocation, advice size, locality, deterministic preparation and full cost. |
| finite_single_level_retrieval, finite_single_level_crossover | Retain algebraic identity; defer changed packet format | Prove scaled decoder and full signed polynomial unscaling, qualify bit widths, adapt admission and producer. |
| finite_structured_contraction, finite_structured_gir | Promote ownership quotient as a narrow algebraic candidate; defer global factor elimination | Exact owned observation at every axis for unchanged scheme and masks; update physical execution and arithmetic certificate. |
| finite_interface_width, finite_unified_contraction | Retain cut-frontier theorem as optional research | Actual compact hint labels, compatible joins, candidate and bit-cost proofs; no assumption that ordinary cluster treewidth controls scope. |
| practical_resource_gate, practical_separator_gate | Retain conditional lower bounds and rejection diagnostics | Explicit hypotheses; these are not general GIR or #SAT lower bounds. |
| finite_hierarchical_contraction, finite_mixed_hint_contraction | Freeze alternative factor-network implementations | Reopen only with a demonstrated end-to-end benefit or explicit bounded adaptive fallback. |
| finite_projected_lattice, finite_side_marginals | Freeze basis optimization | Rank alone is not a cost metric; natural marginal overlap can be worse than Boolean substitution. |
| finite_response_frontier | Freeze first-owner scalar counter | Reopen only with a full-axis resource argument and realistic admitted parameters. |

The 33 experimental files at the research snapshot are retained rather
than deleted, because negative results prevent repeating costly searches.
This does not promote them into the public Lean import root or count them
as theorem qualification.

## Key findings and claim boundaries

- The finite-parameter sweeps do not establish a practical crossover.
- The single-level symbolic crossover fixture at k=5555,t=267,g=7,q=256
  reproduces dyadic exponent 64566, packet coordinate width 1563 and
  rate upper bound approximately 0.999985065345. A second fixture
  k=5560,t=266,g=7,q=64 reproduces exponent 64618. Replayed both committed
  certificate function bodies; these are sufficient enumeration-envelope
  thresholds for a proposed construction, not actual elapsed time,
  necessary thresholds, or the canonical schedule.
- One 1000-variable chain was counted exactly, but has low dependency
  width and is easy for ordinary dynamic programming. Two 1000-variable
  synthetic regular fixtures remain beyond tested resource envelopes;
  candidate-scope upper bounds do not prove lower bounds on other plans.
- The 252-slot r=0 frontier experiment evaluates only a first owned
  contribution, not a complete model count; the original unary formula
  has one satisfying assignment. Other axes cancel the excess.
- Rank reduction can enlarge weighted scopes. Dynamic key-coordinate
  compression preserves the number of distinguishable states.
- Most experimental tests ran function bodies with supplied imports in
  a JavaScript runtime. Native Node CLI and Lean correspondence are
  not qualified. Do not promote this evidence to kernel or machine-cost
  certification.

## Canonical-engine audit

The following source-level audit uses current main, not an experimental
replacement. It deliberately makes no claim to have benchmarked the
physical machine.

| Canonical source / declaration | Observed behavior | Candidate |
|---|---|---|
| GIR/Counting/SchemeCounter.lean: countWithScheme | Full advice, axis, split advice, bounded mask loops | Preserve baseline; do not replace all loops at once. |
| GIR/Counting/SchemeCounter.lean: schemeContract | Full product of cluster polynomials; owner filter only at end | Ownership quotient, applied before product formation. |
| GIR/Counting/SchemeCounter.lean: schemeClusterSum | Recomputes cluster variable/predicate lists; scans selected incidences; enumerates words and builds local assignment lookup | Reuse cluster lists and fixed incidence partitions across visits, if not already done by physical implementation. |
| GIR/Scheme/Definition.lean: schemeLinearPart | Scans all terms, splits by current marker coordinate, inserts exact terms | Prepare/aggregate nonzero same-key coefficients; maintain exact split semantics. |
| GIR/Algebra/Polynomial.lean: insertTerm, mul, product | Linear search insertion and nested term-pair multiplication | Support and transient-list size reduction before replacing arithmetic containers. |
| GIR/Counting/Scheduled.lean: countGeographicScheduled, countGeographicDirect | Uses universalK(4*b) for both branches; direct branch has cap zero | Audit direct-branch dimensions and zero-degree specialization first. |
| GIR/Geography/SchemeCorrespondence.lean: directInc, direct_marker_distance | Direct terms and all geographic addresses use 2*k zero coordinates | Width and axis-loop overhead are avoidable candidates. |

The source-level cluster lists and polynomial operations may already have
more efficient realizations in open operational work. Coordinate with
those branches before implementation; do not duplicate their infrastructure.

### P0: direct branch specialization and real baseline

The scheduled direct branch is especially relevant to finite inputs:
its selection is all false, advice is empty, all terms have marker
degree zero, and its geographic addresses are all zero. For positive
width the only possible owner is axis zero. Every later axis contributes
zero. The current functional schedule still constructs the large scheduled
width 2*universalK(4*b), even in the direct branch.

First verify the actual producer and machine path; this audit concerns
the functional source. Candidate changes, in order of independence:

1. Prove a zero-marker, positive-width owned-observation identity and
   skip owner axes after zero where that condition is established.
2. Prove directPrepared with a smaller fixed positive width (e.g. k=1)
   gives the same admitted direct count. A result-level equality can
   follow from the existing exactness theorem for each valid width,
   but the operational refinement must also match the new executable.
   Preserve the original threshold and validity/refusal behavior.
3. Only then integrate scalar arithmetic for the zero-marker case.
   Do not replace the direct branch with an unqualified global oracle.

This removes needless parameter-dependent work, not the direct branch's
exhaustive cluster assignment cost. All variables occupy one cluster
there; no claim of finite subexponential performance follows from
reducing the width. Also charge threshold and schedule computation.
Do not silently alter scheduledPrepared or the named machine.

### P1: ownership quotient (general branch)

Use the existing algebra, not a new generic counter. The narrow
mathematical boundary is GIR.Algebra.CoefficientAlgebra.observe_mul,
observe_add, ownedSum_observe and GIR.Algebra.OwnershipPartition.

Fix the current uniform cutoff c and axis a. For valid width-u
exponent vectors, define a projection: discard e[a]>c, keep e[a],
saturate each earlier e[b] at c+1, forget later coordinates. Product
is coordinate addition followed by the same projection (overweight
current coordinate is absorbing zero). The earlier saturation identity
min(c+1,min(c+1,x)+y)=min(c+1,x+y) establishes compatibility.
The observation is one exactly when all earlier coordinates are
saturated. This reproduces owner c e = some a, even for negative
coefficients and repeated keys.

Deliver in small independent stages:
- Prove exponent projection and projected multiplication compatibility,
  including equal width hypotheses and zero cases.
- Prove observed signed equality for add, neg, mul, scalar, sum and
  product using existing coefficient algebra.
- Refine schemeLinearPart, schemeClausePart, schemeClusterSum and
  schemeContract without changing advice/selection enumeration,
  SchemeValid, cap or final exactness statement.
- Derive support ceiling (c+1)(c+2)^a, also bounded by (M+1)^u
  for degree-bounded reachable products. Include transient insertion
  cost, coefficient mass and exponent encoding; avoid a worse
  parameter-dependent overhead in the growing schedule.
- Connect the physical arithmetic implementation and producer to the
  same executable. Kernel and differential verification alone do
  not establish bit complexity.

Do not use plain PolyEq between a projected list and the original
polynomial: their exponent keys differ. The correct equivalence is
the projected coefficient equality / pulled-back observation.
No weakened correctness contract or new axioms are acceptable.

### P2: further optimizations after the canonical baseline

Nonuniform ownership has a valid coverage condition
sum_a(c_a+1)>D_max, but changes both enumeration caps and owner
partition. Do not relax the current stronger support gate in place.
Introduce a separate certified vector-cap admission contract only
after the uniform quotient is qualified. Likewise, consider
occupied-block allocation improvements only with complete
preparation, locality, advice and arithmetic cost evidence.

## Required baseline receipt

Pin executable, theorem revision, input digest, parameter schedule and
environment. Measure or certify the same complete counting path:
input and reduction, sparsification DFS and leaf multiplicity,
parameter calculation, scheme preparation, advice generation, masks,
assignment visits, polynomial operations, signed accumulation and
final output. Record all owner axes and refusals, peak live storage
and coefficient bit widths. Include small brute-checked cases,
structured cases, bounded-occurrence nontrivial cases and admitted
large-branch cases where feasible. If the scheduled large branch
cannot be instantiated at practical size, say so; do not substitute
an exploratory parameter grid and call it the scheduled executable.

Compare unchanged baseline versus one candidate at a time, using
identical inputs and exact expected output. Require Lean kernel
qualification and the physical cost correspondence before promoting
an improvement into the uniform theorem. Keep parameter/overhead
constants explicit; a fixed-parameter bound does not automatically
give a single uniform subexponential machine.

## Current decision

Freeze the exploratory track at this evidence. Begin canonical
direct-branch audit and quotient proof/refinement on separate focused
branches when dependencies and verification permit. No canonical
Lean source is changed by this consolidation, and no merge of #212
is implied. The final operational theorem remains open.
