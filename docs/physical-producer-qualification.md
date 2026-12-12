# Physical producer convergence qualification

The fixed static command graph is in `GIR/Complexity/Machine/PhysicalProducerComposition.lean`.
It uses 280 Boolean registers and 224 Boolean stacks. The original worker snapshots and exact copied blobs are in physical-producer-convergence.json.

Local numeric layout audit: Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52).
Command: `lean GIR/Complexity/Machine/ProducerLayoutAudit.lean`.
Exit 0; source Git blob 0b29186ae3c380218f6edbb6e881cbb4636ec709, SHA-256 8cd4e39d143d88ec8f891ff91d45726869a5617a908b53390ae8091cc5ed9cbf.
Numeric register and stack partitions are nonduplicated and in bounds; intended shared ports and the unary axis delimiter identity hold. Axiom reports: propext, Classical.choice, Quot.sound, or none; no sorryAx.
This is an independent numeric audit, not a proof of service frame preservation or end-to-end execution.

The fixed producer graph requires concrete implementations and measured ordered-prefix contracts for the services listed in its Services structure. They include actual local checks, prepared radices, operand resets, advice constant computation, retrieval-candidate preparation and canonical sparse collision merging. No full producer trace or uniform machine theorem is claimed. Full and focused source replay of the convergence head remains required.
