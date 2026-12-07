# Count-preserving bounded-occurrence reduction

Status: mathematical scope implemented and individually qualified; cumulative milestone replay remains required.

## Mathematical contract

For valid input (n,F), write (r=\operatorname{reduce}(n,F)), (L=|F.\mathrm{flatten}|) and (m=|F|). The executable reduction satisfies:

- Exact count: original model count equals (2^{r.\mathrm{unused}}) times the reduced model count.
- Exactly (L) copy variables; at most (m+L) rows and (3L) literal positions.
- Degree at most three, clause width at most three, distinct in-range identifiers within each clause.
- The actual geographic graph admission check accepts the reduced instance. Duplicate literals, tautologies, empty rows and unused variables retain exact semantics.

## Formal declarations

- `GIR.Reduction.cycle_satisfied_iff` (PR #17).
- `GIR.Reduction.numberRows_bijective` (PR #27).
- `GIR.Reduction.project_satisfying_reduce`, `lift_satisfies_reduce` (PR #31).
- `GIR.Reduction.occurrence_count_preserving`, `reduce_unused_exact` (PR #33).
- `GIR.Reduction.occurrence_structural_bounds`, `occurrence_reduction_correct` (PR #36).
- `GIR.Reduction.reduce_validGraph`, `occurrence_oracle_count_preserving` (results-layer bridge).

All structural bounds count literal positions with multiplicity. They do not establish a machine bit-cost bound. The oracle identity is a mathematical specification, not a replacement for or correctness proof of the geographic algorithm.

## Qualification

The combined SAT proof candidate at d0480334d5b6c2d0bb75362fcc92d0c455240d37 passed focused pinned Lean 4.34.1 replay (56 examples) and repository kernel CI (run 47893481029). The new admission/oracle bridge was checked locally against the exact defining expressions; its actual imported-module replay and the additional fixtures must pass full CI on the new head. Use `lake build`, `python3 scripts/check_dependencies.py`, and `bash scripts/check.sh`; the current replay audits all transitive axioms against the foundational allowlist. No unauthorized axioms, executable changes, or exponential fallback are permitted.

Integrate the child histories into the milestone only after exact-head qualification and review.

## Integration receipts

The results-layer admission/oracle bridge and occurrence proof were integrated from #36 after successful kernel qualification at `d2ff88ed85330011a0ffec2a5aa5e4de1869bfc8`. The milestone with #4 integrated passed kernel run 47898082731 at `99355b785c1bfc806ea70d08b8920477d2c0f0bf`. The subsequent cumulative candidate with ownership and contraction requires its own replay.
