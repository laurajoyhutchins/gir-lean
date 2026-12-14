/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.NumberedWitnessList
import GIR.Complexity.Composition.PolyTWitnessListMore

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (flatten isEmpty head? headD tail getLast? zipStep_poly zip optionMap optionBind optionGetD optionIsSome optionIsNone eqStep_poly)

end Groundwork.NumberedPolyTWitness
