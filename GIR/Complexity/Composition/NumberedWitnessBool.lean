/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import GIR.Complexity.Composition.NumberedWitnessFold
import GIR.Complexity.Composition.PolyTWitnessBool

/-! Legacy names for the single certified witness compiler. -/
namespace Groundwork.NumberedPolyTWitness

export PolyTWitness (and' or' not' xor' toNat' decide_eq_true decide_eq_false decide_and decide_or decide_not decide_eq decide_ne beq' bne')

/-- Legacy spelling of the single equality witness class. -/
abbrev NumberedEqT := PolyTWitness.EqTWitness

end Groundwork.NumberedPolyTWitness
