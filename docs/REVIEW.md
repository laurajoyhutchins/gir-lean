# Independent complexity-theory review

This is a mathematical reading and reproduction guide, not a claim of independent peer review. The manuscript is the primary exposition; this page identifies the exact claim, source locations, and evidence boundary.

## What to check first

Start with the [manuscript](../blueprint/README.md), the [exact contract](../GIR/Contract/Specification.lean), the [final theorem](../GIR/Complexity/Composition/PolyTFinalTheorem.lean) and the [hosted qualification receipt](verification/hosted-acceptance-qualification.md). The formal proof and hosted replay are complete; external review of the mathematical interpretation is the next research objective. The contract's historical introductory comment calls it a candidate; the December 11 evidence refers to its historical definitions. This candidate changes literal-index encoding to binary and requires current-tree qualification.

The key quantifier order is

    ∃ P, ExactOn P allCNF ∧
         ∀ p q > 0, ∃ C > 0, d, ∀ F : width3,
           HaltsWithin P (encodeCNF F) (encodeAnswer (cnfCount F))
             (C * (length (encodeCNF F)+1)^d * 2^ceil(p*n/q)).

The headline declaration is:

~~~lean
theorem exists_subexponential_countSAT :
    ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3
~~~

Its witness is `theMachine`, chosen from a compiler theorem independently of p and q; `theMachine_accepts` supplies both conjuncts. The contract does not require an extracted transition table. The model is deterministic because its step is a function; its fixed statement trees, labels, local state and Boolean-stack alphabet are finite. This rules out a unit-cost unbounded integer machine. Check the finite-machine simulation argument and the encoding translation when deriving the ETH consequence. A poly(input length) factor is explicit. Wider CNF has exactness only.

## Mathematical dependency map

The paths in this table refer to the frozen proof closure now integrated into main. The file extension is .lean. The manuscript supplies the mathematical development; inspect the statements and actual proof dependencies rather than inferring equivalence from similar names.

| Question | Source and declaration |
| --- | --- |
| What problem and time model are specified? | GIR.Contract.Specification: CNF, encodeCNF, encodeAnswer, Program, HaltsWithin, ExactOn, UniformOn, Accepts |
| Does signed retrieval recover the requested bit? | GIR/RobustRetrieval/Linear: recover_linear, recover_distance; Coefficient: coefficient_closed (namespace GIR.Linear) |
| Does the placement satisfy the complete counting contract? | GIR/Geography/Certification: scheduledPrepared_schemeValid |
| Is the reconstructed count exact? | GIR/Counting/ModelCountEquality: countWithScheme_eq_modelCount; AxisIndependentPolynomial; CoefficientSum |
| Does the quotient preserve the owned coefficients? | GIR/Algebra/OwnershipQuotient: project_add, cells_formula, index/decode lemmas |
| Is occurrence multiplicity correct? | GIR/SAT/OccurrenceMultiplicity: models_length_eq_unusedFactor_mul_reducedLength; GIR/Complexity/Composition/PolyTLeafRun: finalize_restores_modelCount, runs_exact |
| Is the actual terminal admitted and its reduced size bounded? | GIR/Complexity/Composition/PolyTDFSResources: Normalized.terminal_admits_geographicCounting |
| What parameters actually run? | GIR/Complexity/Parameters/{Scale,SparsificationThreshold,UniformParameters,SparsificationSchedule} |
| Is key enumeration and preparation charged? | GIR/Complexity/Geography/{PolyTHintKeys,PolyTPreparationResources}: scheduledKeys_runs_uniform, runs_uniform |
| Are table allocations and loop counts bounded? | GIR/Complexity/Composition/{PolyTScheduledArithmetic,PolyTScheduledDimensions,PolyTScheduledResource,PolyTPreparedDimensions}: structuralExponent_sublinear, scheduled_physical_dimensions, scheduled_dimensions_subexponential, preparedCounter_polynomial_in_dimensions |
| Is the concrete leaf, not a hypothetical service, exact and cheap? | GIR/Complexity/Composition/PolyTConcreteLeafResources: PolyTLeafRun.geographicLeaf_exact_subexponential |
| Does DFS compose actual terminal runs and bound all reachable states? | GIR/Complexity/Composition/PolyTDFSResources: sparsifiedCounter_exact_subexponential, sparsifiedCounter_exact_subexponential_on_rawCNF |
| Do raw encoded inputs reach that exact counter? | GIR/Complexity/Composition/PolyTContractCounter: wordCounter_exact_subexponential_on_width3, wordCounter_exact_above_width3, wordCounterCompiler |
| Is the compiler cost charged, including canonical output? | GIR/Complexity/Composition/{PolyTFrozenLowering,PolyTUniformHost,BooleanStackLowering,ContractMachine,PolyTWordOutput}: exists_compiled_program_with_polynomial_overhead, host_cost_le |
| Is the final theorem unconditional? | GIR.Complexity.Composition.Acceptance: accepts_of_runs (conditional composition); GIR/Complexity/Composition/PolyTFinalTheorem: wordCounter_compiles_with_polynomial_overhead, theMachine_accepts, exists_subexponential_countSAT (premises discharged) |

The acceptance statement, not an earlier candidate leaf or abstract uniformization lemma, is the final claim. The resource theorem bounds both actual stepped time T and all reachable carried-state sizes S, then charges a fixed compiler overhead c(T+1)(L+S+1)^c. Review the Carried/Enc relation in the vendored compiler and the actual operational runs, including normalization, preparation, dense allocation, signed integer arithmetic and output conversion. This is where an apparently fast source algorithm could otherwise hide an uncharged operation.

## Independent review priorities

1. **Specification and uniformity:** expand `Accepts`, `ExactOn` and `UniformOn`. Check the quantifier order and that the time bound applies to all width-at-most-three inputs, not only admitted leaves.
2. **Correctness:** inspect retrieval, coefficient ownership, actual terminal admission and exact count transport. Check empty formulas, signed cancellation and unused variables.
3. **Cost:** trace the concrete counter's actual runs and carried-state bounds through the growing schedule and generic compiler. Check initialization, dense allocations, signed arithmetic, output and input length.
4. **Decision consequence:** independently justify polynomial simulation of the fixed Boolean-stack model and standard input-encoding conversion. Kernel acceptance of the stated contract is distinct from formalizing that external simulation.
5. **Reproduction:** replay the qualified revision below with pinned dependencies and compare the actual theorem type and axioms.

## Historical local evidence

Recorded local qualification: 11 December 2026, Lean 4.34.1 with the pinned offline Mathlib cache. The archive is named gir-frozen-acceptance-proof.zip. Its SHA-256 is

    007e10b62faf0a555eafbe38a751d46310868784d531eca3053a97d18a3fc4c9

The historical archive is retained in the author's research library and is not distributed here. The integrated source and later hosted receipt are now available in the repository; reproduction of the historical archive itself requires its hash-matching bytes.

| Artifact | SHA-256 |
| --- | --- |
| FrozenContract.lean (historical path) | 3392d789ce6dd8abd6afaccf29155ee5f5cf3bea633ecf766ecbf823cb0ea83f |
| GIR/Complexity/Composition/PolyTFinalTheorem.lean | cbe1efc21e382def95f395920c94ad7f4c9a881786061dab48b94f44f3f80c76 |
| final-source-manifest.json | a181fefff3496055af591eaf1c3a5455f1b15ebf44f0f83b256406e2512e6475 |
| final-theorem-replay4.log | fe102fc497dbeec16dc6f061d53b3193c9685f2f402fe3491dae085233022a98 |

The frozen contract Git blob is bd54042d52ac860bbdb40159af1f77576ea04055. The recorded replay passed 229 source modules (3 rebuilt; 226 fingerprint-validated cached receipts), with 51 direct external import modules. The post-replay source/dependency/object hash audit matched all 229. Both theMachine and theMachine_accepts reported exactly propext, Classical.choice and Quot.sound, no sorryAx.

The archive contains the replay source tree, logs, build receipts, source manifest and replay helper scripts; it does not contain the Lean runtime or the external compiled Mathlib cache. With the pinned dependencies restored according to the replay environment, the recorded command was:

~~~sh
python replay.py GIR.Complexity.Composition.PolyTFinalTheorem --jobs 1 --timeout 300
~~~

For an independent replay, do not trust old compiled local proof objects or cached local receipts as evidence by themselves. Rebuild the local closure in a fresh environment, check dependency identities, inspect the exact contract, and run the equivalent of:

~~~lean
import GIR.Complexity.Composition.PolyTFinalTheorem
#check GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT
#print axioms GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT
#check GIR.Complexity.PolyTFinalTheorem.theMachine_accepts
#print axioms GIR.Complexity.PolyTFinalTheorem.theMachine
#print axioms GIR.Complexity.PolyTFinalTheorem.theMachine_accepts
~~~

Reject non-foundational axioms, sorryAx, changed contracts, missing source identities, or a final theorem with unresolved hypotheses. The repository build and declaration-link checker are not substitutes for the fresh source replay; the successful hosted run performed all three.

## Hosted integrated qualification

On 11 December 2026, [run 48871607288](https://github.com/laurajoyhutchins/gir-lean/actions/runs/48871607288) qualified PR #258 at head `d7f042c3ad3b026b2d5ee2bd737771783e9af2db`, checking out merge candidate `6e1cfd52fa7c7070cfb91fa8c6b208df9fe8541e`. The merged main commit `16f57c481d212935cb32f63f94a044aa1887599e` has the identical Git tree `de7b135cefcf98e7e492f62578111e42fdb28904`. The clean replay covered 449 modules, 7,963 audited repository declarations and 10,621 transitive axiom reports; 40 blueprint links resolved with the allowed foundational axioms. The final theorem and named machine both reported exactly the three permitted axioms. The detailed [hosted receipt](verification/hosted-acceptance-qualification.md) records this evidence separately from the historical local manifest, whose six integration differences are unchanged.

## Remaining external review and optional engineering

- Obtain independent reproduction and review of the integrated specification and proof; hosted CI is not an independent research group's review.
- Independently compare the stated math with Lean hypotheses, especially the terminal mass bound, actual advice and mask domains, table dimensions, encoded state measure, finite-machine semantics, and uniform quantifiers.
- Independently replay the frozen theorem and inspect its complete axiom dependency set.
- Extract a concrete finite transition table if desired and perform differential tests and performance measurements. The named program is selected noncomputably via Classical.choose from the proved existence result, not serialized in the archive. This does not invalidate the classical existence statement, but executable extraction is not established by the local theorem receipt.
- Verify precise bibliographic metadata of the prior preprints and complete an external complexity-theory review before treating the ETH claim as independently established.

No experimental constraint-decomposition extensions, native runtime claims, practical speedups, or unpublished research on stronger constructions are needed for the stated acceptance theorem.
