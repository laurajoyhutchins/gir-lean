import Lake
open Lake DSL

package gir

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "0c200c9b54fe785fbaeea52be8f47c60245788bc"

require «cslib-frontier» from git
  "https://github.com/cslib-community/cslib-frontier.git" @ "0480d924cec38026a0c9cc9a35944eaa52970337"

/-- Local, immutable proof support; no external research repository dependency. -/
lean_lib OAI where
  allowNonModules := true
  srcDir := "vendor"
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib GIR where
  allowNonModules := true

lean_lib GIRTests where
  allowNonModules := true

/-- Optional reuse experiment; not a default target. -/
lean_lib AnthropicProbe where
  allowNonModules := true
  srcDir := "vendor/anthropic"
  roots := #[`AnthropicProbe, `GIRHostSize, `GIRHostTerminal, `GIRHostResult, `GIRSignedFold, `ToTuring, `StepMachines, `Groundwork, `StepMachineStatements, `NetworkStatements, `ThreeSatStatement]
  globs := #[.one `AnthropicProbe, .one `GIRHostSize, .one `GIRHostTerminal, .one `GIRHostResult, .one `GIRSignedFold, .submodules `ToTuring,
    .submodules `StepMachines, .submodules `Groundwork, .one `StepMachineStatements,
    .one `NetworkStatements, .one `ThreeSatStatement]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- Optional theorem-first acceptance research; not a default target. -/
lean_lib GIRAcceptanceProbe where
  allowNonModules := true
  srcDir := "research/contract"
  roots := #[`FrozenContract, `ContractInput, `FinalAcceptance, `RawCounter, `ContractGIRBridge, `CounterTests]
  globs := #[.one `FrozenContract, .one `ContractInput, .one `FinalAcceptance, .one `RawCounter, .one `ContractGIRBridge, .one `CounterTests]

/-- Cross-library proof, separate from the frozen qualification target. -/
lean_lib GIRCSLib where
  allowNonModules := true
