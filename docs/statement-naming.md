# Semantic statement inventory and naming

Source review pinned to main `4f02859dc033cf8cb5cc4426a6c9157d71714188` (after #279).
This is a naming refactor, not a new proof or qualification receipt. The first
batch renames 22 supporting declarations and consolidates the duplicate finite
reference count into GIR.CNF.modelCount. The public roots remain unchanged. In particular, #277 owns the separate
acceptance dependency audit; #276/#278/#280 own active resource refinements.

## Scope and reproducible inventory

The pinned tree contains 353 Lean files, including 264 under GIR/:

| Area | Modules |
| --- | ---: |
| Algebra | 16 |
| CNF | 2 |
| Complexity / Asymptotics | 7 |
| Complexity / Composition | 57 |
| Complexity / Enumeration | 12 |
| Complexity / Geography | 19 |
| Complexity / Mathematical | 8 |
| Complexity / Parameters | 8 |
| Complexity / Polynomial | 28 |
| Complexity / Representation | 14 |
| Counting | 28 |
| Foundations | 8 |
| Geography | 22 |
| Results | 7 |
| RobustRetrieval | 8 |
| SAT | 16 |
| Scheme | 4 |

The checked-in statement-inventory.tsv is a pinned lexical review aid, not an
elaborated environment export. It records file, line, kind, and source name.
The complete naming inventory should use the elaborated environment rather
than grep for theorem: names are qualified, theorem types may span lines,
and the environment includes generated and private declarations. The proposed
exporter in scripts/StatementInventory.lean records owner, full name,
declaration kind, private-name flag and pretty-printed type.

After building the exact tree (including supplemental modules), run:

~~~sh
lake build GIR GIRAcceptanceProbe
python3 scripts/statement_inventory.py > /tmp/gir-statements.jsonl
~~~

The first JSON record identifies the checkout and requested modules; remaining
records are elaborated declarations, sorted by name. Private/generated
declarations are included rather than guessed to be public. Filter constructors
and recursors separately when reviewing mathematical statements. Generated
equation theorems are not hand-renaming targets. The exporter excludes vendored
modules and test-only modules and includes the first-party acceptance contract.
A source file with no declarations is valid. Pretty-printed types are for review,
not a canonical kernel hash or an equivalence certificate. The Git revision does
not certify freshness of prebuilt artifacts: build the exact checkout first.

The exporter is new and has not yet been replayed on the pinned Lean toolchain.
The module counts and reviewed statements below are source observations only;
no full elaborated declaration count is claimed.

## Naming conventions

- Definitions and values: lowerCamelCase; types, structures and predicates:
  UpperCamelCase, following existing Lean convention.
- Theorems: snake_case relation suffixes, retaining exact lowerCamelCase
  definition names when naming the relation (e.g. countWithScheme_eq_modelCount).
- Prefer subject_relation_object_of_hypothesis for specific equations and
  inequalities; prefer subject_property for named semantic properties.
- Reserve exact for exactness relative to an identified mathematical count,
  uniform for a single witness with the correct uniform quantifier order, and
  sublinear/subexponential for the actual asymptotic conclusion.
- Distinguish execution (`runs`, `haltsWithin`) from correctness (count identity),
  admissibility, and resource bounds. State time/space or steps/state size
  when both are bounded. Do not call an abstract charge a machine time bound.
- Use domain names that expose width-at-most-three versus arbitrary CNF,
  validity, terminal size, and schedule conditions. Avoid narrow/wide where
  the exact threshold is not obvious.
- Prefer mathematical `modelCount` to `oracle` for reference semantics. Do
  not conflate distinct raw, typed, and encoded representations: preserve
  bridge theorems unless definitional equality and consumers justify removal.
- Avoid redundant namespace prefixes, chronological labels, milestone IDs,
  generic `concrete`, `original`, `expected`, and `result` unless the
  contrast is essential. Retain PolyT on declarations genuinely tied to the
  compiler interface. Do not rename vendored upstream APIs.
- Preserve the exact final theorem type, its one fixed Program, the frozen
  contract, axiom allowlist, and the existing qualification history. A name
  change is not a new mathematical result.

## Reviewed declaration families

The following source-level review is not exhaustive. Names are relative to
the given namespace; the right column is a proposed naming direction, not a
claim that a renamed declaration already exists.

| Namespace / current declaration | Actual role | Naming direction |
| --- | --- | --- |
| GIR.CNF.modelCount | Exhaustive finite reference count | Keep |
| GIR.CNF.satisfiesCNF | Boolean formula satisfaction | Consider satisfies inside CNF |
| GIR.Counting.oracle | Reference model count, not an executable oracle | Consolidate with CNF.modelCount after checking all uses |
| GIR.Counting.modelCount_eq_oracle | Definitional equality of reference counts | Retire only after reference consolidation |
| GIR.Counting.countWithScheme_eq_modelCount | Valid-scheme signed count identity | Keep |
| GIR.Counting.countWithScheme_nonnegative | Nonnegativity under scheme validity | Keep |
| GIR.Counting.countWithScheme_toNat_eq_modelCount | Natural readout identity | Keep |
| GIR.Counting.countPrepared_original | Prepared count equals explicit nested advice/axis/mask contraction folds | countPrepared_eq_contractionFold |
| GIR.Counting.countGeographicScheduled_eq_some_oracle | Scheduled admitted counter exactness | countGeographicScheduled_eq_some_modelCount after semantic consolidation |
| GIR.Geography.scheduled_scheme_valid | Scheduled construction produces a valid scheme | scheduledScheme_valid or actual subject name after checking type |
| GIR.SAT.Occurrence.occurrence_count_preserving | Count restoration with unused-variable factor | modelCount_eq_unusedFactor_mul_reducedModelCount |
| GIR.SAT.Occurrence.oracle_eq_unusedFactor_mul_reducedOracle | Same preservation at oracle boundary | Retire after consolidation if truly redundant |
| GIR.SAT.Occurrence.reduce_validGraph | Downstream admission | Keep |
| GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle | Actual occurrence-reduced counter exactness | countWithOccurrenceReduction_eq_some_modelCount |
| GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_some_oracle_of_graphCount | Conditional transport from exact admitted-graph counter | Same modelCount vocabulary, preserve hypothesis suffix |
| GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_none_of_invalidInput | Invalid input refusal | Keep |
| GIR.SAT.Occurrence.countWithOccurrenceReduction_eq_none_of_leafRefusal | Leaf refusal transport | Keep |
| GIR.SAT.Sparsification.countSparsificationLeaf_eq_some_rawCount | Exact raw width-three leaf count | Keep rawCount while raw representation remains |
| GIR.SAT.Sparsification.countSparsificationLeaf_complete_of_graph | Conditional exactness | countSparsificationLeaf_eq_some_rawCount_of_graphCount |
| GIR.SAT.Sparsification.countSparsificationLeaf_complete_of_reduced_count | Conditional exactness | countSparsificationLeaf_eq_some_rawCount_of_reducedCount |
| GIR.SAT.Sparsification.canonical_terminal_contract | Size bound, graph admission and raw count restoration | canonical_terminal_size_admission_count, or keep a named bundled predicate |
| GIR.Complexity.PolyTPreparationRun.runs | Actual preparation execution with explicit time and state size | preparation_runs (if namespace is renamed), otherwise runs_with_resource_bound |
| GIR.Complexity.PolyTContractionRun.runs_exact | Exact contraction execution | contraction_runs_exact outside current namespace; preserve actual count target |
| GIR.Complexity.PolyTLeafRun.final_count | Multiplicity restoration at leaf output | finalize_eq_modelCount after reference consolidation |
| GIR.Complexity.PolyTLeafRun.runs_exact | Conditional exact leaf composition | runs_exact_of_preparation_and_dense_runs |
| GIR.Complexity.PolyTLeafRun.concreteDenseRunBound | Dense execution bound | denseCounter_run_bound, consistent with its predicate |
| GIR.Complexity.PolyTLeafRun.concreteLeaf_runs_uniform | Exact leaf execution with uniform step and reachable-state size bounds | concreteLeaf_runs_uniform_time_space |
| GIR.Complexity.PolyTDFS.scheduled_visits_le | Concrete derivation node-count inequality | scheduled_nodeCount_le |
| GIR.Complexity.PolyTDFS.concreteCounter_runs_uniform | Exact typed counter execution with uniform time and space | concreteCounter_runs_uniform_time_space |
| GIR.Complexity.PolyTDFS.concreteCounter_raw_runs_uniform | Raw width-three counter execution with uniform time and space | concreteCounter_raw_runs_uniform_time_space |
| GIR.Complexity.PolyTContractCounter.wordCounter_wide | Exact run for formulas outside width three; no subexponential bound | wordCounter_runs_exact_of_not_width3 |
| GIR.Complexity.PolyTContractCounter.wordCounter_narrow | Exact width-three run with uniform time and space | wordCounter_runs_uniform_time_space_of_width3 |
| GIR.Complexity.PolyTUniformHost.host_bound | Arithmetic absorption of time/space host overhead | host_cost_le |
| GIR.Complexity.PolyTUniformHost.uniform_host_result | Generic uniform finite-machine result | Name by actual compiler conclusion, not result |
| GIR.Complexity.PolyTFrozenLowering.exists_contract_lower | One program and fixed polynomial host overhead for all runs | exists_program_haltsWithin_of_runs |
| GIR.Complexity.PolyTFinalTheorem.concrete_lowering | Existence of a lowering satisfying the frozen endpoint | wordCounter_exists_program_haltsWithin |
| GIR.Complexity.PolyTFinalTheorem.theMachine | Fixed classically selected program, not an extracted transition table | Keep unchanged; canonical named machine |
| GIR.Complexity.PolyTFinalTheorem.theMachine_accepts | Public frozen acceptance theorem | Keep unchanged; canonical acceptance theorem |
| GIR.Contract.V1.Accepts | Frozen exactness and uniformity predicate | Keep unchanged |

`theMachine` is the canonical name, not a naming-cleanup candidate.
The distinction between the public acceptance theorem and the classically
selected program must remain visible. Naming the program "executable" or
"extracted" would imply an artifact that the current declaration does not supply.

## Migration order

1. Establish a complete statement inventory and review type/domain vocabulary.
2. Consolidate reference semantics and exactness theorem families, checking
   definitional equality and actual reverse references.
3. Normalize resource and run theorem names after the active proof PRs land.
4. Preserve the fully qualified public roots `theMachine` and `theMachine_accepts`.
   Update GIR imports, blueprint links, README, scripts, and reviewer-facing
   documentation for other renamed declarations. Historical receipts remain
   tied to the old revision; do not rewrite them.
5. Use focused builds, declaration link checks and the existing qualification
   process for changed mathematical sources. Do not add compatibility aliases
   just to retain obsolete internal names.

Do not equate name similarity with theorem equivalence or unused status.

## Implemented first batch

Proof source revision: `e81d6c83d86fd36c45d9efb17225f9f6eef3dd48` (the inventory snapshot is pinned to this
revision, not subsequent documentation commits).

- 22 supporting declaration names replaced, not aliased; the duplicate
  `GIR.Counting.oracle` and its reflexive bridge `modelCount_eq_oracle` removed.
- `GIR.CNF.modelCount` is now the single ordinary finite CNF count. Raw,
  typed, and encoded representation bridges remain. The occurrence list
  length identity remains separate from the public model-count identity.
- The exact names `scheduledPrepared_schemeValid`,
  `models_length_eq_unusedFactor_mul_reducedLength`,
  `modelCount_eq_unusedFactor_mul_reducedModelCount`,
  `concreteDense_run_bound`, and `exists_tm_outputsInTime_uniform` were
  selected to reflect the actual statements instead of their provisional
  naming directions above.
- Updated active proof references, tests, blueprint links, reviewer guide,
  and declaration closure audit. Historical receipts and vendor code remain
  untouched; historical milestone entries may retain their original names.
- Both fully qualified public roots and the frozen contract remain unchanged.

Static post-change scan: 393 Lean/active script/blueprint/reviewer files,
zero fetch failures, zero old-name references in that scope, all 22 new names
have exactly one explicit declaration, no qualified references to the
removed oracle, and no changed vendor blobs. This is not Lean elaboration.

The pinned lexical inventory lists 3101 matching declarations across 270
first-party source files (test/fixture contract files excluded). It does not
include generated declarations or guarantee complete parsing of Lean syntax.
Counts: 2032 theorem, 894 def, 141 abbrev, 27 structure, 4 inductive, 3 class.

## Reconciliation with #282

Main advanced to `77f584a63b46eee354671d6f70d5a7d3d0dcb427` during this
refactor. All 62 retired Lean files remain deleted; the manuscript and
acceptance dependency audit incorporate the new main revisions. The source
catalog was filtered against the reconciled proof tree `915ba9f33f01e93d1ca98b19f63f030098d09b5d`; no
surviving first-party catalog source file changed during the reconciliation.
The current tree contains 202 GIR modules below GIR/ and 292 Lean files
in total. Current lexical inventory: 2582 source declarations
(136 abbrev, 767 def, 1647 theorem, 26 structure, 3 inductive, 3 class). The earlier
inventory counts above describe the pre-retirement revision, not current HEAD.
Kernel qualification remains outstanding.

## Qualification follow-up

The initial focused build found one unresolved unqualified oracle reference;
the blueprint compiler found an unescaped underscore. Both are corrected,
including the manuscript's escaped prose references to renamed statements.
A source scan across 306 Lean and TeX files found no remaining oracle calls
or unescaped underscores inside texttt (the remaining oracle mentions were
comments). The public acceptance root built in the initial focused run,
but that run was not green. The full kernel job was skipped on the draft.
The focused workflow now qualifies the exporter on a small imported fixture
and exports the real elaborated inventory only when its tooling changes;
there is no new standalone workflow or recurring inventory build. The
actual proof and exporter qualification remain pending until checks pass.

## Second pass: the mathematical backbone

The first pass made the names precise; the second favors short, readable
mathematical conclusions rather than spelling out every implementation detail
in the identifier. The statements and proof bodies (apart from references)
are unchanged. A subexponential name below refers to the original uniform
bound on actual stepped time and all reachable state sizes, in the declared
ambient dimension, with the polynomial input-size factor explicit in the type.
Terminal leaves retain their validity and terminal-size hypotheses.

| Read in mathematical order | Declaration | Meaning |
| --- | --- | --- |
| Retrieval | GIR.Linear.recover_linear | Recover the requested bit |
| Geographic placement | GIR.Geography.scheduledPrepared_schemeValid | Valid scheduled scheme |
| Reconstruction | GIR.Counting.countWithScheme_eq_modelCount | Exact model count |
| Reduction | GIR.SAT.Occurrence.modelCount_eq_unusedFactor_mul_reducedModelCount | Restore unused-variable multiplicity |
| Terminal reduction | GIR.SAT.Sparsification.canonical_terminal_reduction_correct_and_bounded | Count restoration, bounded size, graph admission |
| Preparation | PolyTPreparationRun.preparation_exact_subexponential | Correct scheduled preparation within uniform resources |
| Contraction | PolyTContractionRun.contraction_returns_owned_sum | Actual run returns the signed owned coefficient sum |
| Physical dimensions | PolyTDenseTraversal.scheduled_dimensions_subexponential | Uniform subexponential dimensions of admitted scheduled data |
| Prepared counting | PolyTDenseTraversal.preparedCounter_polynomial_in_dimensions | Exact scheme count within a polynomial of physical dimensions |
| Leaf | PolyTLeafRun.geographicLeaf_exact_subexponential | Correct terminal leaf within uniform resources |
| Sparsification | PolyTDFS.sparsifiedCounter_exact_subexponential | Exact typed width-three count within uniform resources |
| Encoded width-three input | PolyTContractCounter.wordCounter_exact_subexponential_on_width3 | Exact run, uniform time and state-size bounds |
| Wider input | PolyTContractCounter.wordCounter_exact_above_width3 | Exact run, no subexponential claim |
| Lowering | PolyTFrozenLowering.exists_compiled_program_with_polynomial_overhead | One program implementing every run of a certified counter |
| Fixed program | PolyTFinalTheorem.wordCounter_compiles_with_polynomial_overhead | Specialization to the actual encoded counter |
| Acceptance | PolyTFinalTheorem.theMachine_accepts | Both frozen properties for the named witness |
| Headline (separate PR #284) | PolyTFinalTheorem.exists_subexponential_countSAT | Explicit existential statement over the same contract |

No compatibility aliases are introduced. Keep the fully qualified public
witness and acceptance names unchanged. Historical receipts describe their
original source revisions. New names require new qualification.

## Third pass: supporting mathematical mechanisms

The next layer is named by its conclusion, retaining the existing hypotheses
and distinctions between mathematical correctness, actual execution, and bounds.

| Previous declaration | New declaration |
| --- | --- |
| `decode_correct` | `decode_eq_value` |
| `scheduled_view_properties` | `scheduledScheme_dimensions_locality_and_exactness` |
| `scheduled_signed_incidence` | `scheduledScheme_preserves_signedIncidences` |
| `scheduled_checks_congr` | `scheduledChecks_depend_only_on_cluster` |
| `scheduled_split_unique` | `exists_unique_compatible_splitAdvice` |
| `scheduled_split_sound` | `acceptedAdvice_eq_actualAdvice` |
| `machine_runs_dimension_bound` | `contraction_polynomial_in_dimensions` |
| `preparedCounter_runs_dimension_bound` | `preparedCounter_polynomial_in_traversalDimensions` |
| `start_orbit` | `sparsificationTraversal_preserves_modelCount` |
| `goodVisit_size` | `visitContext_size_le` |
| `terminal_admission` | `terminal_admits_geographicCounting` |
| `accumulator_bound` | `countAccumulator_size_le` |
| `budget_polynomial` | `preparationBudget_polynomial` |

The scheduled scheme property theorem also supplies dimensions and degree
budgets, so its name includes dimensions as well as locality and exactness.
The traversal theorem supplies a concrete orbit, node count, exact sum of
scores, and admissibility/size invariants, not merely a count identity.
Only the preparation-side budget_polynomial is renamed; the distinct
robust-retrieval advice-budget lemma is unchanged. No aliases or new
assumptions are introduced. Vendor code and frozen contract are unchanged.
