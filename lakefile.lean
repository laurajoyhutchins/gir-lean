import Lake
open Lake DSL

package gir

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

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

/-- Opt-in replay of the concrete finite program, not the typed counter. -/
lean_exe gir_machine_replay where
  root := `GIRMachineReplay

/-- Native runner for the actual typed GIR counter. -/
lean_exe gir_count where
  root := `GIRCount
