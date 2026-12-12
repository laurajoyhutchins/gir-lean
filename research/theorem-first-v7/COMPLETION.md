# GIR theorem-first: contraction compiler and allocation, v7

## Verified acceptance-bearing delta

- `PolyTContractionRun.alloc_runs_bounded` and `allocationBudget_le` charge the actual buffer allocator, all radix and zero-table prefixes; time is exactly axis + 1 + cells cap axis.
- `PolyTDenseProduct.product_poly` compiles the actual fold of convolutions, with shape preservation and unsigned mass bound on arbitrary encoded tables. No validity promise is smuggled into the compiler certificate.
- `PolyTContractionRun.machinePoly` proves `IsPolyT machine` conditional on exactly `PolyT (fun p : AssignmentInput => assignmentStep p.1 p.2.1 p.2.2)`. It composes actual allocation, assignment cursors, cluster fold, color multiplication, readout, and the compiler's existing bind.
- `preparedCounterCompiler` in the integration fixture applies that exact same premise to the actual outer `PolyTDenseTraversal.body machine`, not a new counting body. Four kernel product fixtures pass.

## Remaining direct dependencies

1. Compile the same `assignmentStep`: actual split-retrieval checks and typed marked linear/clause factor construction, using #261 and the verified product fold. No additional general-purpose algebra is required by this gate.
2. Bound actual cluster and color runs using scheduled assignment counts, coefficient mass and physical table dimensions. The allocator's part is closed. Instantiate `ContractRuns`, `DenseRunBound`, and the leaf resource theorem.
3. Compose normalized DFS, whole-counter resource theorem, V1 Boolean-stack/canonical output refinement, and unconditional acceptance.

## Verification boundary

Pinned Lean 4.34.1: v6 focused dependency replay PASS (136 visited, 92 built). All four new source files passed, including four kernel regression examples. Successful replay logs and allowed-axiom report in `contraction-compiler-replay/`. The allocator module section was successful before the subsequent independent product module initially failed; only its successful section is retained here. No new unauthorized axioms, no new reference fallback. No full repository integration, uniform contraction bound, or new end-to-end native regression. No remote changes or GitHub Actions. Unfinished split-check draft excluded from qualified packet.

---

# GIR theorem-first: single contraction execution

## Latest verified delta

`PolyTContractionRun.machine : PolyTDenseTraversal.Contraction` is concrete. `runs_exact` proves finite execution with exact signed output for encoded Prepared records whose keys are Nodup and have weight at most d. It allocates the radix weights and zero coefficient table, streams the actual cluster assignments and colors, uses the existing marked algebra, and reads the owned coefficient suffix. The two key hypotheses must be instantiated on actual scheduled prepared inputs. No preloaded contraction is used. `PolyTContractionTable.algebra_related` relates the list view to the existing array algebra, including shape. The local term and scalar insertion certificates pass.

## Remaining acceptance gates

1. Prove `IsPolyT PolyTContractionRun.machine`, in particular the actual `assignmentStep` (typed local checks, factor construction, and dense product with polynomially bounded intermediate lengths). Finite `Runs` is not a bit-cost certificate; the pure assignment transition still lacks a compiler proof.
2. Replace finite existential bounds in `cluster_runs` and `colorTable_runs` with scheduled uniform bounds, including the allocation size, cluster assignment counts, coefficient/table prefix sizes, and contraction result length. Instantiate `ContractRuns` and `DenseRunBound (body machine) C` using existing uniform envelopes.
3. Discharge the leaf wrapper premises, normalized DFS, whole-counter resource bound, V1 Boolean-stack refinement, and unconditional acceptance.

## Qualification

Focused dependency build reports PASS 105, exit 0, with 24 existing dense-vs-sparse differential fixtures passing. Three inherited compiler modules required proof-only repairs: PolyTDensePair, PolyTDenseConvolution, PolyTDenseReadout. Definitions and theorem statements are preserved. See `contraction-replay/qualification.json`, exact source manifest, repair diffs and per-module successful logs (some logs also record earlier failed attempts; only successful module sections count). No full combined-branch replay or new native end-to-end contraction regression has been performed. No GitHub branch changes or Actions dispatches; temporary source transfer document trashed.

---

# GIR theorem-first: outer dense traversal composition

## Latest verified acceptance-bearing delta

`PolyTDenseTraversal.body D : Stepped PreparedOutput Nat` is the actual prepared-data counter wrapper, with exactly one fixed executable parameter `D : Contraction` (one signed contraction). It computes radices from prepared blocks and keys, visits eta, axis, gamma, and admitted bounded-weight masks in original order, then accumulates signed child results. No Cartesian advice archive or global assignment enumeration is allocated by this outer wrapper. The only callback is an actual stepped computation, not a supplied mathematical function. `specification` and proof-side `digits`/`selections` are not runtime data.

- `bodyIsPolyT` compiles the same four-level body conditional on `IsPolyT D`.
- `body_runs` gives actual `Runs` conditional on `ContractRuns D p v b`; the witness supplies a common child time/space and coefficient length bound on admitted tuples only. `totalBudget` explicitly propagates all intermediate cursor, context, signed-sum and child-state bounds.
- `body_runs_exact` connects the actual result to the original `countWithScheme` using the exact signed contraction specification, not a preloaded output. The original functional count and schedule admission proofs must be used at the final leaf boundary.
- Seven test-only sentinel guards passed, including exact counts of admitted visits, zero cap, signed-negative result, and empty advice domains. These do not verify the actual contraction.

## Remaining gates (dependency-driven)

| Gate | Remaining premise |
| --- | --- |
| Single contraction | Implement `D : Contraction` with actual cluster assignments, split-hint checks, shared dense product, signed readout, and compiler/run certificate on admitted inputs. Reuse #258/#261; do not add a second polynomial backend. |
| Uniform dense body | Instantiate `ContractRuns` for scheduled outputs and prove `totalBudget` fits the existing fixed polynomial times sublinear exponential envelope; transport `countWithScheme` to reduced model count. This is what closes `DenseRunBound (body D) C`. |
| Complete leaf | Instantiate previous `PolyTLeafRun.machine`, `leafIsPolyT`, `runs_uniform` with this body and its proved bound. |
| DFS / final root | Actual normalized DFS, terminal admission, whole-body uniform bound, V1 Boolean-stack/canonical-output compiler refinement, named unconditional acceptance, full independent replay. |

## Integration and replay

Pure cursor declarations were extracted verbatim from the previously verified cursor walk source: `FiniteCursorWalk` (and `.trans`, `.inductFrom`) from `Machine/MeasuredIteration.lean`, and the body of `Machine/ProducerControlTraversal.lean` into `Enumeration/CursorTraversal.lean`. The bridge changes only its import. On integration move those declarations to the pure modules and adjust old imports (do not retain duplicate declarations). This avoids importing the old explicit physical ports into the new typed compiler. `EnumerationAccounting` is unmodified upstream source. Original Git blob hashes and new source hashes are in `dense-qualification.json`. Local replay used Lean 4.34.1 and restored pinned Mathlib. Compile `GIR.Complexity.Composition.PolyTDenseTraversalResources` with the existing dependency closure, then `GIRTests.PolyTDenseTraversal`. The compiler and traversal audit portions are from individually successful module builds; their later dependent checks were fixed and replayed successfully. Full combined repository integration and qualification remain outstanding. No remote branch changes or Actions dispatches. Both temporary source transfer documents were trashed.

---

## Previous v4 completion ledger

# GIR theorem-first dependency resolution: leaf composition

## Latest verified dependency delta

The source-order occurrence-copy reduction now has a polynomial compiler certificate (`PolyTOccurrenceRun.reduced_poly`), exact equality to the native `reduce` including all row order and duplicate occurrences (`reduced_eq`), and the actual polynomial preparation input and unused-variable multiplication (`preparationInput_poly`, `finalize_poly`). No normalization or exponential model enumeration occurs in these implementations.

`PolyTLeafRun.machine D` is one stepped leaf wrapper from unreduced terminal CNF and an explicit original ambient list. It invokes the qualified preparation machine on the actual reduced data, passes the exact resulting prepared object and cap to `D`, and restores unused-variable multiplicity only when `D` reports its result. `runs_exact` consumes the existing occurrence multiplicity theorem; `leafIsPolyT` compiles the very same composition, given `IsPolyT D`. Its run time is bounded by `Tprep + 1 + Tdense`; its state size by `size x + max Sprep Sdense + 1`.

`PolyTLeafRun.runs_uniform D C` proves the combined leaf resource statement from `DenseRunBound D C`. The latter requires actual runs on `expected x` with the correct reduced model count and uniform bounds, only for valid terminal inputs satisfying `TerminalSize C x` (reduced dimension ≤ `C * scheduleScale(n)^4 * n` and reduced rows ≤ `2*N+1`). This is the existing terminal-density boundary, not an asserted subexponential leaf guarantee on arbitrary unsparsified CNF. DFS must still establish this admission condition from its actual terminal selector. The polynomial pre-input construction size and preparation resource envelope are discharged, not additional premises.

| Acceptance dependency | Status |
| --- | --- |
| Raw contract input and wider-CNF branch | Previously focused verified |
| Occurrence reduction and exact multiplicity restoration | Focused verified |
| Geographic preparation execution, compiler, uniform resources | Previously focused verified |
| Prepared-data dense counting body | OPEN: construct concrete `D : Stepped PreparedOutput Nat`; prove `IsPolyT D` and `DenseRunBound D C` on actual prepared outputs. Coordinate #258/#261/#253, no alternative polynomial representation. |
| Complete geographic leaf | Conditional composition verified; instantiate `D` rather than add isolated components |
| Actual normalized DFS and terminal admission | OPEN: use existing terminal density and visit bounds and the instantiated leaf |
| Whole GIR body uniform run | OPEN: specialize `ContractGIRBridge.accepts_of_gir_runs` after DFS |
| Boolean-stack compiler refinement and canonical output | OPEN |
| Unconditional acceptance and independent full replay | OPEN |

The dense body is not implemented in this packet. `DenseRunBound` is an explicit outstanding premise, not a theorem or an assumed oracle. The wrapper does not enumerate models at runtime. `models` occurs only in the specification and proof. The full acceptance root remains conditional. No remote branches changed; no Actions dispatches. Seven kernel regression examples passed for reduction and multiplicity only, not a performance test or an end-to-end dense count. Exact original dependency blobs verified against #258 are in `leaf-qualification.json`.

## Replay

Overlay the v3 packet and the four new composition modules; compile in order `PolyTOccurrenceRun`, `PolyTLeafRun`, `PolyTLeafCompiler`, `PolyTLeafResources`, then `GIRTests.PolyTLeafReduction`. Lean 4.34.1, pinned Mathlib, existing PolyT source closure. Successful logs and SHA-256 manifest included. The last focused traversal visited 105 modules including external dependencies; this is not full combined-head qualification.

---

## Previous preparation result (retained for context)

# GIR theorem-first dependency resolution: preparation execution closed

## Latest focused result

`GIR.Complexity.PolyTPreparationRun.machine` is one typed `Stepped Input Output` preparation computation. Its input is the explicit original ambient unit-list, reduced ambient unit-list, and reduced CNF. Its result encodes all fields of the original `scheduledPrepared 1 (rate a) (rate a) n f`, plus `scheduledCap`. The machine computes the parameters and threshold itself and selects the direct or geographic branch. The direct branch does not enumerate public keys; the geographic branch enumerates the actual keys and constructs the placement, blocks and incidences. No prepared tables are supplied.

- `runs`: exact result with a bound on the actual number of steps and every reachable state, including the final result.
- `preparationIsPolyT`: existing compiler certificate for that same machine, including init, step and out.
- `runs_uniform`: there exist fixed natural K,d and sublinear H such that every input has an exact run with both T and S bounded by `K*(size x+2)^d*2^(H x.1.length)`. It reuses `keyExponent_sublinear`; it does not claim a polynomial in binary width for public key enumeration.

All three declarations replayed successfully on Lean 4.34.1 with only propext, Classical.choice and Quot.sound in their printed axiom closures. The focused dependency rebuild compiled 76 modules (105 visited, including external imports). The two added modules were checked in that restored working tree. See logs and `preparation-source-manifest.json`. No standalone runtime benchmark was added. No remote branches changed or Actions dispatched. This is not full combined-head qualification, and the exact theorem is over encoded typed preparation data, not V1 machine words. The existing `accepts_of_gir_runs` remains conditional.

## Dependency delta

| Gate | Status |
| --- | --- |
| G2 geographic preparation from explicit reduced formula and dimensions | Focused verified: actual run, compiler instance and uniform T/S |
| G2 occurrence reduction from raw/terminal CNF | Open; must construct the input to the above machine and account for unused variables |
| G2 complete dense geographic contraction | Open; compose the existing dense product/hint/readout/cursor results into the actual leaf execution |
| G3 normalized sparsification DFS | Open; actual branch selection, terminal scheduling, counting and visit bound |
| G4 full width-three body run and uniform resources | Open; compose leaf and DFS and specialize `girRuns` |
| G5 V1 Boolean-stack lowering and canonical output | Open |
| G6 named closed acceptance and independent replay | Open |

Next acceptance-bearing unit: a complete geographic leaf, not another inventory of independently certified helper functions. Compose occurrence reduction and this prepared result into the existing dense traversal. Retain the original ambient dimension for schedule and resource bounds; the reduced dimension must be bounded using the existing terminal envelope.

## Replay

Restore Lean 4.34.1 and the pinned Mathlib cache; use the existing GIR source closure and compiler sources listed in the manifest. Overlay the local geography modules in this packet. Compile `GIR.Complexity.Geography.PolyTPreparationRun`, then `GIR.Complexity.Geography.PolyTPreparationResources` with `lean -j1 -o ...` in dependency order. Previous contract bridge sources are retained below. No vendored code is copied into this packet.

---

## Previous root status (retained for context)

# GIR theorem-first dependency resolution, 2026-12-10

## Root actually used

`GIR.Complexity.ContractGIRBridge.accepts_of_gir_runs` (kernel checked) specializes the previously verified `FinalAcceptance.accepts_of_runs`. The exact #12 V1 contract is unchanged. This is conditional, not acceptance. The remaining computational argument is the actual width-three GIR `body : Stepped Raw Nat`, and the actual lowering into a V1 `Program`. Fixed K,d,c and sublinear f,g must be proved for that same body/program. No machine, compiler, or rate is chosen per input.

## Resolved premises

| Original gate | Concrete declaration and result | State |
| --- | --- | --- |
| R01: raw contract format | `ContractInput.parse_exact`: decode all V1-encoded formulas to (ambient n, ordered list of rows of (index, sign)); `parse_poly`: actual scanner and projection compile; `scan_growth`: constant encoded-length growth per consumed bit. | Focused verified |
| R01: exact count reference transport | `ContractGIRBridge.input_eq`, `gir_width`, `count_eq`, `asContract_girInput`: same clause syntax and model count as existing GIR rawCount, preserving unused variables and duplicates. Assignment enumeration order is not assumed equal; filtered sets and nodup prove equal cardinalities. | Focused verified |
| X01: wider CNF | `RawCounter.wide`: actual stepped assignment expansion, `widePoly`, `wide_runs`, `counter_wide_runs`; root derives wider runs. | Focused verified at typed execution layer; shared lowering still required |
| M01: outer counter | `RawCounter.counter body` fixed parse, exact dispatch, state routing. `counterPoly` composes with an existing IsPolyT body; `counter_narrow_runs` preserves T and adds one to S for sum tag. | Wrapper verified; GIR body open |
| A01: root composition | `accepts_of_gir_runs` consumes only the GIR rawCount body-run witness, fixed uniform bounds and approved lowering, with sublinear exponent proofs. No independent wideRuns premise. | Conditional root verified |

The wide branch is deliberately exponential and may materialize all assignments. It is entered only on input with a clause longer than three. It is not the GIR algorithm or a hidden reference call on width-three inputs. No practical performance claim. The reference functions assignments and cnfCount are used in the specification and the correctness proof; the wide executable expands a live list one coordinate per step and evaluates that list. Invalid words outside the encoding image remain unconstrained by V1. The parser initializes the typed state using a PolyT fold. Its physical time is covered by compiler init, not counted as free host work. The remaining compiler refinement must cover that initialization and canonical output.

## Remaining root dependencies (do not expand standalone inventories)

1. **GIR body `Stepped Raw Nat`, with IsPolyT**: assemble the chosen dense geographic counter, occurrence reduction and actual normalized DFS. Reuse v4 preparation components, #258/#261/#253 dense/hint/cursor work, #251 typed resource results, #259/#260 visit/dimension results, and #244 integration. In particular, do not substitute `Stepped.ofFun uniformCount` without its actual operational polynomial certificate; do not use exhaustive evaluation on width-three CNF.
2. **GIR body run theorem**: discharge `girRuns` in `accepts_of_gir_runs` using `uniformRun_exact`, actual completed traversal, and terminal/visit envelopes for T and all reachable-state S on the same body. The ambient schedule and threshold computation remain inside this body; parser qualification does not resolve schedule or occurrence reduction. Any unproved leaf callback, state-size bound, or transition cost must be exposed and closed, not assumed.
3. **Shared lowering**: derive `lower` for `counter body` into the exact V1 Boolean-stack `Program` and canonical unsigned little-endian output. The existing `exists_tm_result` returns framed Sym words; its result alone does not prove this. If polynomial overhead differs from the root interface, adjust the arithmetic composition explicitly, not the V1 contract.
4. **Final named artifact and independent combined replay**: instantiate the conditional root with one body/program and no assumptions, then qualify whole dependency closure, exact statement and paper. No remote branch was modified and no Actions run was dispatched.

## Qualification and replay

Three new Lean source files (`ContractInput`, `RawCounter`, `ContractGIRBridge`) and `CounterTests` passed with Lean 4.34.1. Twelve evaluator guards passed; the artificial narrow sentinel only tests dispatch and is not the GIR algorithm. All printed axiom reports in the included logs contain only permitted axioms. The exact 11 existing bridge-source blobs match #258; no changed definitions in them. Focused replay used the existing restored compiler and Mathlib objects. This does not qualify a combined repo head. See `qualification.json` for hashes and axiom reports, and the prior completion ledger for upstream dependencies. Some linter warnings remain; none is a kernel failure.

Local commands in the recovered `/mnt/data/gir-theorem-first/check` source root, with the prior runtime and dependency cache:

```sh
export PATH=/mnt/data/gir-work/toolchain/lean-4.34.1-linux/bin:$PATH
export LEAN_PATH="$PWD:$PWD/deps"
lean -j1 -o ContractInput.olean ContractInput.lean
lean -j1 -o RawCounter.olean RawCounter.lean
lean -j1 -o ContractGIRBridge.olean ContractGIRBridge.lean
lean -j1 CounterTests.lean
```

`ContractInput` imports FrozenContract and ToTuring.Lib.List3; `RawCounter` imports the earlier root and StepMachines.Prog.Stepped; `ContractGIRBridge` reuses GIR.SAT.Sparsification.RawModelCount from #258. On integration use the exact pinned vendor and GIR sources and the previous root module, not a separate compilation backend. The packet includes no copied vendor source.
