# Mathematical sparsification dependency extraction

Stacked on #270 (constructive PolyT witnesses), starting at `934f190d530c261e7179f7cd6bfe4a2c751c4708`.
This is a separate dependency-minimization task, not a new proof of counting or a second compiler. No changes to the acceptance statement, existing compiler, or parent branch are made by the initial inventory.

## Initial evidence

The canonical executable is `PolyTContractCounter.wordCounter`; the final compiler path is `PolyTFrozenLowering.exists_contract_lower`. The old OAI `SparseCountProgram.lean` still imports `SparseAccumulatorProgram`, `SparseFrontierProgram` and `SparseControllerProgram`, while containing mathematical DFS and selected-path lemmas. `PolyTDFSDerivation.priority_mass_decrease` already isolates the literal-mass decrease argument, and the typed DFS uses `SparsePriority` and `SparseCharging`. These are candidates for dependency extraction, not evidence that any particular declaration is dead. The vendor manifest still deliberately retains nine historical roots, including operational ones.

## Qualification sequence

1. Run the new read-only inventory after building the parent:
   ```sh
   lake env lean scripts/AcceptanceVendorClosure.lean > acceptance-vendor-closure.tsv
   ```
   Its two roots are the actual named machine and the actual acceptance theorem. It traverses declaration types, values, inductive constructors and recursor rules across repository and vendor module owners instead of stopping at OAI as the existing GIR-only inventory does. A declaration not reached by this traversal is only a candidate: public API, tests, other roots, elaboration dependencies and imported instance/tactic infrastructure also matter.
2. Inventory direct consumers of the mixed sparsification modules, including maintained tests, public GIR roots, and the independent injection PR #267. Separate selected-path and count-preservation lemmas from serialized state and physical execution. Preserve all mathematical definitions, theorem types, and necessary proofs.
3. Change imports or extract exact source ranges using the existing vendor provenance protocol. Narrow the historical vendor root set only after checking all surviving consumers; update the vendor inventory and root module together. Keep original hashes and historical receipts. No compatibility shims or axiom changes.
4. Rebuild all affected consumers and the public root, run vendor and dependency checks, repeat the declaration audit and perform fresh full kernel/axiom qualification of the final theorem and maintained tests. Keep the frozen contract and its exactness/time quantifiers unchanged.

## Scope boundary

Do not replace the Boolean-stack lowering, numbering, or output adapter here: those are the compiler boundary shared with #270. Do not duplicate its constructive witness work or #267's injection proof. Preserve all geographic and uniform resource mathematics. No actual deletion is claimed by this initial audit; the new inventory has not yet been run against a built Lean environment.

