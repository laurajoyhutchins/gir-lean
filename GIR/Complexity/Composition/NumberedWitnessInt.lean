/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Numbered counterpart of the existing arithmetic witness work, PR #272,
commit ce396dcd82cc4b54272f20025a89d3a134d6309e.
-/
import GIR.Complexity.Composition.NumberedWitnessNatProduct
import ToTuring.Lib.Int
import GIR.Complexity.Composition.PolyTWitnessInt

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (rep sgn' natAbs mkZ' natCast toNat negZ addZ subZ mulZ decide_ltZ decide_leZ)

end Groundwork.NumberedPolyTWitness
