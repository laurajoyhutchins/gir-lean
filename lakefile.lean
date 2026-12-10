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
lean_lib GIR

lean_lib GIRTests

/-- Optional reuse experiment; not a default target. -/
lean_lib AnthropicProbe where
  srcDir := "vendor/anthropic"
  roots := #[`AnthropicProbe, `GIRHostSize, `ToTuring, `StepMachines, `Groundwork, `StepMachineStatements, `NetworkStatements, `ThreeSatStatement]
  globs := #[.one `AnthropicProbe]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
