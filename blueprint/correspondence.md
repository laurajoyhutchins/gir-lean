# Formal correspondence and qualification

The headline theorem (with the frozen contract namespace open) is

    theorem exists_subexponential_countSAT :
        ∃ M : Program, ExactOn M (fun _ => True) ∧ UniformOn M width3

Its fully qualified name is `GIR.Complexity.PolyTFinalTheorem.exists_subexponential_countSAT`. It follows directly from the named-machine witness and acceptance theorem in the frozen 11 December 2026 proof closure:

    GIR.Complexity.PolyTFinalTheorem.theMachine_accepts :
      GIR.Contract.V1.Accepts GIR.Complexity.PolyTFinalTheorem.theMachine

The frozen specification, exact hashes, source map, replay instructions and review boundaries are collected in the [independent reviewer guide](../docs/REVIEW.md). The historical local replay and the later [hosted qualification receipt](../docs/verification/hosted-acceptance-qualification.md) are recorded separately. Hosted CI qualified the exact integrated tree; neither receipt establishes independent external statement review.

## Manuscript-to-proof index

The manuscript uses mathematical statements with their full hypotheses. The following names identify the decisive formal counterparts in the frozen closure; the integrated public root passed a new declaration audit of all 40 active links. A related declaration's existence alone is not a proof of statement equivalence.

| Manuscript topic | Frozen declaration or component |
| --- | --- |
| Robust linear retrieval | GIR.Linear.recover_linear, recover_distance, coefficient_closed |
| Prepared scheme and actual advice fibres | GIR.Geography.scheduled_scheme_valid, scheduled_split_sound, scheduled_split_unique |
| Common reference polynomial and reconstruction | GIR.Counting.markedReference_equiv_of_axis, countWithScheme_eq_modelCount, countWithScheme_toNat_eq_modelCount |
| Dense ownership quotient | GIR.Algebra.OwnershipQuotient.project_add, cells_formula, index_decode, decode_index |
| Occurrence reduction and multiplicity | GIR.SAT.Occurrence.occurrence_count_preserving; PolyTLeafRun.final_count |
| Actual normalized terminal and admission | PolyTSparsificationSyntax.Normalized.terminal_admission |
| Growing parameter and physical dimension inequalities | PolyTDenseTraversal.structuralExponent_sublinear, scheduled_physical_dimensions, uniform_physical_dimensions |
| Uniform preparation | PolyTHintKeys.scheduledKeys_runs_uniform, PolyTPreparationRun.runs_uniform |
| Concrete prepared contraction | PolyTDenseTraversal.preparedCounter_runs_physical_bound |
| Actual exact leaf and DFS | PolyTLeafRun.concreteLeaf_runs_uniform, PolyTDFS.concreteCounter_runs_uniform |
| Raw input counter | PolyTContractCounter.wordCounter_narrow, wordCounter_wide |
| Operational lowering | PolyTFrozenLowering.exists_contract_lower, PolyTUniformHost.host_bound |
| Fixed named machine and uniform acceptance | PolyTFinalTheorem.concrete_lowering, theMachine_accepts, exists_subexponential_countSAT |

Abbreviated namespaces above are expanded by the source paths in the reviewer guide. The final acceptance lemma has no undischarged hypotheses. The named machine's definition uses classical choice; an extracted executable is not part of the frozen evidence.

## Historical receipts

The [previous main-branch correspondence ledger](https://github.com/laurajoyhutchins/gir-lean/blob/45e34cd01f6c69f7e538338e8f59bb05f59e24f6/blueprint/correspondence.md) records earlier component qualifications and their exact commits. Those receipts document the historical integration; they do not substitute for the frozen final replay.

The declaration-link CI tests resolution and foundational axiom dependencies, not semantic equivalence between the manuscript and Lean. The active links were checked against the integrated import root in the successful hosted run. Additional final-theorem links and exact statement correspondence remain matters for review.
