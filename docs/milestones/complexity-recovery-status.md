# Complexity proof qualification

The full recovery build, including density, machine contracts, and arithmetic,
passed at revision 1b908b799a4e67a70b84f402a1598fcf2eb8920c: [kernel and axiom receipt](https://github.com/laurajoyhutchins/gir-lean/actions/runs/47886201232).
The standalone regression build also passed at that revision:
https://github.com/laurajoyhutchins/gir-lean/actions/runs/47886201287.

The subsequent integration moves the verified source closure and adapters into
the normal GIR Lake package. Its own combined-head verification is required;
the earlier isolated receipt does not qualify the new module paths.

| Component | Local location | Prior qualification / remaining obligation |
|---|---|---|
| Exact disjoint counting sparsification | vendor/OAI/.../SparseCountProgram.lean | Kernel verified at recovery revision |
| Raw representation and exact count | GIR/SAT/Sparsification/Bridge.lean | Kernel verified at recovery revision |
| Terminal literal degree and reduction size | GIR/SAT/Sparsification/Density.lean | Kernel verified at recovery revision; preserves 4*M^2*n bound |
| Constructive callback DFS and sharp visit transfer | GIR/SAT/Sparsification/{ConstructiveDFS,VisitTransfer}.lean | Kernel verified at recovery revision, conditional on leaf contract |
| Threshold program, DFS native and resource contracts | GIR/Complexity/Operational.lean; vendor/OAI | Kernel and axiom audit passed at recovery revision |
| Unsigned binary arithmetic, machine simulation | GIR/Complexity/Operational.lean; vendor/OAI | Kernel and axiom audit passed at recovery revision; signed arithmetic extension open |
| Actual scheduled terminal counter | GIR/Results/SparsifiedCount.lean | Executable adapter; correctness and native refinement open |
| Enumeration, support, bit lengths | GIR/Counting and GIR/Complexity | Open |
| Coupled uniformization | complexity-coupled-schedule.md | Conditional asymptotic derivation, not final theorem |
| End-to-end complexity | GIR/Results | Open |

Exact original blob identities for every vendored declaration and provenance
of the adapted constructive DFS are in [vendor/SOURCES.json](../../vendor/SOURCES.json).
The root import is GIR.lean; no generated recovery workspace is needed.
The standard axiom allowlist remains propext, Classical.choice and Quot.sound.

Historical source audit, precise hypotheses and resource boundaries:
[operational audit](complexity-operational-source-audit.md),
[reuse inventory](complexity-reuse-inventory.md),
[coupled schedule](complexity-coupled-schedule.md).

## Subsequent integration and prior research

The combined build at 53cc06ef9b65923be8e9e6698284dab89dd00910 built GIR successfully, including the migrated theorem modules, but failed the separate GIRTests target because its library root was missing. See https://github.com/laurajoyhutchins/gir-lean/actions/runs/47890901301 . The missing root is restored in the next change, which also ports original research described in [prior-research.md](prior-research.md). New combined-head qualification is required.
