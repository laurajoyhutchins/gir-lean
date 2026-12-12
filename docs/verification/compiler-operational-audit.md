# Compiler encoded-size and operational review

Reviewed main f03b12c25717d2bc1a7f7e0c868a7cfd6656ca06. This is a source-level
interface audit, not an independent fresh replay of all vendored proofs.

| Boundary | Evidence |
| --- | --- |
| Abstract state size | StepMachineStatements: HasSize Nat/Int measures binary digits; list/product/sum/option instances include constructors. |
| Physical representation | ToTuring/Enc and EncLemmas: len_nat = 3*Nat.size+2; len_int = 3*Nat.size(natAbs)+5; Carried.le establishes len+2 <= 7*size, including compound types. |
| All reached states | Reaches checks initial and terminal states as well as each transition; Reaches.iterate gives the bound for the padded iteration. |
| Actual finite fragments | PolyT requires one fragment, one polynomial, universally quantified input and stack frame, exact output stack, and encoded output-length bound. IsPolyT certifies init, step and out with the same state encoding. |
| Run composition | ToTuring/TM/Run and Frag use actual Mathlib TM2.step, place statements by label injection, and add sequential costs. |
| Host | GIRHostTerminal charges each step and output probe; GIRHostResult charges prologue, initialization, checks, terminal readout, and marker clearing. The length of the output is also bounded. |
| Boolean lowering | BooleanStackLowering packs each four-symbol work stack in two synchronized Boolean stacks; stepAux_lower and run_lower preserve actual transitions. ContractMachine reindexes finite ports, labels and local state. |
| Uniformity | PolyTUniformHost.host_bound combines time and state bounds with fixed overhead c(T+1)(L+S+1)^c; the resulting exponent f+c*g remains sublinear. |

No interface-level uncharged oracle was identified. Enc need not be injective:
the same fragment must work for every encoded input and frame, and the final
observable result is the canonical binary answer. The final theorem does not
quantify over arbitrary state measures or encodings. A complete declaration-level
audit of individual arithmetic and list compilation proofs is distinct from
this review.

## Decision consequence

ETHCorollary constructs a one-bit decision machine from the same typed counter
with a certified output map, proves that count positivity is equivalent to
Sat3.Satisfiable, and targets a rational-rate refutation of ETH on the frozen
encoding with an explicit polynomial input-length factor.

The conventional equivalence outside Lean uses polynomial translation of
standard densely-renumbered width-three inputs into the frozen unary encoding,
duplicate-clause elimination for an n-only bound, and polynomial simulation
of fixed finite Boolean stacks by standard deterministic tapes. For a fixed
program each finite statement tree has a bounded number of primitive stack
instructions. Polynomial overhead preserves a subexponential exponent.

The separately vendored Sat3.ETH_TM uses Sat3.enc (fixed-width binary slots),
duplicate-free input and a real-rate, n-only bound. The follow-up adds a proof candidate for that exact type in
GIR/Complexity/Composition/ConventionalETH.lean. It directly feeds the
standard binary-slot decoder into the same typed GIR counter; no unary
serialization or new counting algorithm is required. ETHInput and ETHRate
adapt the pinned Anthropic decoder, clause cardinality bound, polynomial
absorption and real-rate infimum lemmas with attribution. The new proofs
remain pending kernel qualification.

No Lean toolchain or dependency cache was mounted in the review environment,
so the new declarations require hosted or independent local qualification.
