/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.NumberedWitnessBool
import GIR.Complexity.Composition.PolyTWitnessList

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (len_bound len_bound_mem comp₂ reverseAppend reverse append foldr foldr_add map filter all any flatMap filterMap find?)

end Groundwork.NumberedPolyTWitness
