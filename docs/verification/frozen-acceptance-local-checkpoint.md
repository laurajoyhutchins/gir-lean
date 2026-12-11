# GIR: frozen acceptance theorem closed

## Kernel-verified result

`GIR.Complexity.PolyTFinalTheorem.theMachine_accepts : GIR.Contract.V1.Accepts GIR.Complexity.PolyTFinalTheorem.theMachine`

Lean 4.34.1, pinned offline Mathlib cache. Replay target `GIR.Complexity.Composition.PolyTFinalTheorem`. `final-theorem-replay4.log`: PASS 229 modules (3 built, 226 fingerprint-validated cached receipts). A post-replay check recomputed every source hash, local dependency fingerprint and compiled object hash; all 229 matched. There are 51 direct external import modules from the restored toolchain/package cache. The final theorem and named program axiom reports list exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`.

Frozen contract Git blob `bd54042d52ac860bbdb40159af1f77576ea04055`, SHA-256 `3392d789ce6dd8abd6afaccf29155ee5f5cf3bea633ecf766ecbf823cb0ea83f`, matching its original pinned identity. Acceptance is exact on arbitrary finite CNF and uniform subexponential on width-at-most-three CNF, with the same fixed program for every positive rational rate.

## Acceptance-boundary implementation

- `PolyTContractCounter`: extracts the unary ambient header directly, uses the verified raw parser, routes narrow formulas to the concrete GIR DFS counter and wider formulas to the already certified expansion fallback. Both branches have actual run theorems; narrow runs have the uniform resource bound.
- `ContractAnswer`: canonical little-endian output, including `[false]` for zero, with polynomial compiler certificate.
- `GIRHostResult`: refactored the existing result host theorem to expose the same fragment and its output-length bound; original theorem remains as a specialization.
- `PolyTWordOutput`: strips the framed representation and writes the bits in their original order to the I/O stack, clearing all work stacks.
- `BooleanStackLowering`: two synchronized Boolean stacks per symbolic work stack; preserves each fixed finite TM2 statement and entire run, with no increase in statement-step count.
- `ContractMachine`: bijective numbering of finite stacks, labels and state; preserves actual runs and the frozen canonical initial/halted configurations.
- `PolyTFrozenLowering`: composes the same counter with the existing PolyT host and the canonical Boolean machine. Its fixed polynomial overhead is charged.
- `PolyTFinalTheorem`: names the fixed program via classical choice from the compiler refinement theorem, then instantiates the unchanged acceptance theorem. It does not choose a machine separately for each rate.

## Reproduce

Active source tree: `/mnt/data/gir-work/replay`. Objects: `/mnt/data/gir-work/objects`. Receipts: `/mnt/data/gir-work/build-logs`.

```
cd /mnt/data/gir-work
python replay.py GIR.Complexity.Composition.PolyTFinalTheorem --jobs 1 --timeout 300
```

`final-source-manifest.json` inventories the verified closure, source hashes, dependency fingerprints, compiled object hashes and external imports. `gir-frozen-acceptance-proof.zip` preserves the source closure, logs, receipts, manifest, and replay helper scripts. The Lean runtime and external Mathlib compiled cache are not included in the ZIP; use the pinned existing offline restore assets. The archived receipts are evidence of this sandbox's replay, not a substitute for an independently reconstructed replay.

## Qualification boundary

This is a local kernel-verified formal theorem, not an independently reproduced or externally reviewed result. In particular the compiled `Program` is selected using `Classical.choose`, permitted by the frozen contract; no concrete serialized finite transition table or extracted executable has been generated from that choice-based definition. Practical speed has not been benchmarked here. Independent audit of the formalization, source assumptions, pinned toolchain and dependencies is warranted before a public complexity-theory claim. No GitHub branch changes or GitHub Actions consumption occurred during this local work.
