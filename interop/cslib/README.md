# CSLib Frontier interoperability (experimental)
 
Target: `GIR.eth_is_false_cslib : ¬ Cslib.Complexity.ETH`, using the actual library proposition from `CslibFrontier.Computability.Complexity.FineGrained`. The existing GIR public theorem, pinned Lean 4.36.0 environment, and qualification workflow are unchanged.

Pins: Lean 4.37.0-rc2; CSLib Frontier 0480d924cec38026a0c9cc9a35944eaa52970337; CSLib 25276c4f91decbefca686493af028a1319b293a0; Mathlib 0c200c9b54fe785fbaeea52be8f47c60245788bc. All transitive dependencies pinned in the overlay manifest.

```sh
bash interop/cslib/stage.sh /tmp/gir-cslib
cd /tmp/gir-cslib
lake exe cache get
lake build GIRCSLib.ETH
```

The bridge is based on the canonical contract and binary-index encoding on main. Input.lean handles all CSLib formulas: dense renumbering in the number of occurring variables, preserves literal signs, repeated clauses, empty formulas, empty clauses, and guards wide clauses by a fixed unsatisfiable formula. Natural-number serialization is certified in CSLib's polynomial-time model; dependent Fin witnesses are used only to relate the wire to the frozen contract. ETH.lean transfers actual GIR executions using `TM2.computableInTimeAndSpace_of_outputsInTime`, charges polynomial simulation overhead, and absorbs only the sublinear exponent. No reference to the upstream OpenAI native endpoint or its ETH proof is permitted. The intended proof is independent at the counting-algorithm level.

Status: source candidate, not kernel qualified. The overlay now uses the qualified Lean 4.36 source tree directly, without redundant compatibility edits. The new bridge must pass the isolated workflow before acceptance. No proof holes or replacement ETH definitions are intended.
