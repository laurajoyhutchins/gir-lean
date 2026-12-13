# Mathematical research and verification

- Treat this repository as a self-contained constructive formalization of Mazor and Pass, ECCC TR26-347.
- Preserve the exact mathematical claims, executable definitions and finite representation contracts. Do not introduce sorry, admit, unapproved axioms or weakened specifications to pass a gate.
- Separate robust retrieval, geographic construction, scheme interface, generic counting, reductions and complexity. Keep mathematical dependencies explicit.
- Keep correctness and cost attached to the same executable artifact. Exponential reference computations are specifications and tests, never fast-path fallbacks.
- Add dependencies only when mathematically justified and pin their revisions.
- Submit narrow changes with actual kernel checks, axiom dependencies, exact repository revision and reproducible commands.
- Distinguish candidate statements, written arguments, kernel-checked theorems, finite experiments and end-to-end qualification.
- Do not claim an ETH refutation before proving and independently verifying all required obligations.

## Attribution and source recovery

- Treat original research contributed by the repository owner as native GIR research, including recovered and adapted mathematical results, executable constructions, proofs and tests. Use GIR's mathematical vocabulary and module structure; do not require access to another research repository to understand or build GIR.
- Cite published mathematical results at the point of use, including Mazor and Pass for the underlying construction. Distinguish their results from GIR's independent contributions.
- For vendored or adapted third-party software and formal proofs, preserve all applicable copyright, license and attribution notices. Record the upstream repository, exact revision, source paths, imported declarations and substantive modifications; maintain NOTICE and applicable license texts. Do not relabel third-party material as original GIR research merely because it was recovered through another project.
- Check redistribution rights and license compatibility before importing content. Keep original contributions under the repository license and honor upstream terms for imported material.
- Retain internal migration provenance and verification evidence for reproducibility. Do not publish private repository identifiers, private source links or internal migration records without authorization. Public provenance for third-party material must remain sufficient to locate the upstream sources.
- Requalify adapted proofs against GIR's actual definitions, pinned toolchain and permitted axioms. A historical merge or passing test is not a new kernel verification receipt.

## Canonical architecture cutover

- Use the canonical layout from #134 (or its qualified successor on milestone/bit-complexity) for new proof work. While the migration is qualifying, do not add proof modules to the legacy flat layout; migrate existing branch deltas onto the corresponding canonical integration branch instead.
- Complexity modules must have an explicit owner directory: Asymptotics, Composition, Enumeration, Geography, Mathematical, Parameters, Polynomial or Representation. No flat modules or compatibility shims. Use the canonical GIR.Algebra, GIR.Geography and GIR.SAT namespaces for moved definitions; retain GIR.Counting for the generic counting engine.
- New sources must belong to the acceptance, public mathematical, or maintained verification import closure. Keep unrelated experiments off the canonical branch; do not import an obsolete module merely to satisfy source inventory checks.
- Keep each original branch until the canonical replacement has passed its applicable focused or full kernel/axiom qualification and all unique contributions are accounted for. Close superseded PRs with links to the replacement and pinned source commits. Never change theorem statements to satisfy a rename.

## Declaration classification

- Name declarations by mathematical content, not by proof length or a `lemma_`/`thm_` prefix. Use the standard `theorem` command for proof declarations, including supporting lemmas, propositions and corollaries. Record their editorial roles separately; do not add imports merely to obtain `lemma` syntax.
- Keep auxiliary declarations private only after checking downstream dependencies. Do not change visibility merely because a proof is short.
- Use `def` for specifications, constructions and data-valued certificates; distinguish executable definitions from noncomputable witnesses. A proof-valued certificate may be a theorem. Preserve existing statement types, names, visibility and computational behavior during classification-only edits.
- Maintain the small reviewed role inventory for principal mathematical interfaces; classify unreviewed declarations as unclassified rather than guessing. Use the blueprint for conventional theorem, proposition, lemma and corollary labels and explicit parent results. Do not add redundant aliases or custom declaration commands.
- Run `python3 scripts/declaration_inventory.py --check` for the source-level inventory check. It does not replace Lean elaboration, dependency analysis or kernel replay. See [declaration classification](docs/declaration-classification.md).
- Exclude vendored sources from stylistic changes; retain the frozen contract unchanged.

## Qualification scope

- Use the incremental qualification policy in [scripts/README.md](scripts/README.md#qualification-policy). Routine proof work, renames, module consolidation and implementation changes use the affected import closure, final theorem audit and relevant fixtures.
- Reserve fresh full replay for changes to the protected trust boundaries, toolchain or verification infrastructure, explicit research milestones and fail-closed fallback. Never treat a skipped job as qualification.
- Preserve exact-tree hosted evidence when merging; do not repeat a full replay merely because the merge commit SHA differs. Keep independent mathematical review and proof-ledger admission separate from incremental CI.
