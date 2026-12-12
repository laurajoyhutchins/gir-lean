# Canonical acceptance contract (transitional source location)

The final GIR theorem imports this operational specification and acceptance composition. It is not an experimental candidate. The historical qualification and exact scope of the proof are documented in the [reviewer guide](../../docs/REVIEW.md) and [hosted qualification receipt](../../docs/verification/hosted-acceptance-qualification.md).

`FrozenContract.lean` defines finite CNF semantics, encodings, the restricted finite Boolean-stack machine representation, exactness and uniform time. `FinalAcceptance.lean` composes operational run and resource witnesses. `ContractInput.lean`, `RawCounter.lean` and `ContractGIRBridge.lean` provide the supporting counter interface. The finite fixtures are distinct from universal proofs.

The legacy Lake target name and source location are transitional. Migrate the modules, consumers and verification tooling together; preserve declaration types, encodings and all historical qualification manifests. Do not interpret the exponential reference count as a permitted width-three implementation fallback.

[UNIFORMIZATION.md](UNIFORMIZATION.md) is a historical planning record, not the current completion ledger.
