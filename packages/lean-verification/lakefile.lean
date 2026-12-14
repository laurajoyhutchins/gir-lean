import Lake
open Lake DSL

package leanVerification where
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib LakeWorkspace where
  srcDir := "src/lean_verification/lean"

lean_lib ReplayPlan where
  srcDir := "src/lean_verification/lean"

@[default_target]
lean_exe leanVerificationPlan where
  srcDir := "src/lean_verification/lean"
  root := `ReplayPlan
  exeName := "lean-verification-plan"
  supportInterpreter := true
