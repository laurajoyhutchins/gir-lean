/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Numbered counterpart of the existing arithmetic witness work, PR #272,
commit ce396dcd82cc4b54272f20025a89d3a134d6309e.
-/
import GIR.Complexity.Composition.NumberedWitnessNat
import ToTuring.Lib.List3
import GIR.Complexity.Composition.PolyTWitnessNatMore

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (length size' log2' testBit sum countP count idxOf drop getElem? takeWhile)


end Groundwork.NumberedPolyTWitness
