/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Numbered counterpart of the existing arithmetic witness work, PR #272,
commit ce396dcd82cc4b54272f20025a89d3a134d6309e.
-/
import GIR.Complexity.Composition.NumberedWitnessNatMore
import ToTuring.Lib.Nat2
import GIR.Complexity.Composition.PolyTWitnessNatProduct

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (UnaryWitness mul divFold div mod pow_const pow_unary two_pow unary_min_length div_pow)

end Groundwork.NumberedPolyTWitness
