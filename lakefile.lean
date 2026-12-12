import Lake
open Lake DSL

package gir

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Local, immutable proof support; no external research repository dependency. -/
lean_lib OAI where
  srcDir := "vendor"
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib GIR where
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib GIRTests where
  leanOptions := #[⟨`warningAsError, true⟩]

/-- Optional reuse experiment; not a default target. -/
lean_lib AnthropicProbe where
  srcDir := "vendor/anthropic"
  roots := #[`AnthropicProbe, `GIRHostSize, `GIRHostTerminal, `GIRHostResult, `GIRSignedFold, `ToTuring, `StepMachines, `Groundwork, `StepMachineStatements, `NetworkStatements, `ThreeSatStatement]
  globs := #[.one `AnthropicProbe, .one `GIRHostSize, .one `GIRHostTerminal, .one `GIRHostResult, .one `GIRSignedFold, .submodules `ToTuring,
    .submodules `StepMachines, .submodules `Groundwork, .one `StepMachineStatements,
    .one `NetworkStatements, .one `ThreeSatStatement]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- Optional theorem-first acceptance research; not a default target. -/
lean_lib GIRAcceptanceProbe where
  leanOptions := #[⟨`warningAsError, true⟩]
  srcDir := "research/contract"
  roots := #[`FrozenContract, `ContractInput, `FinalAcceptance, `RawCounter, `ContractGIRBridge, `CounterTests]
  globs := #[.one `FrozenContract, .one `ContractInput, .one `FinalAcceptance, .one `RawCounter, .one `ContractGIRBridge, .one `CounterTests]
