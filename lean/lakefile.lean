import Lake
open Lake DSL

package ArkPrivacyLean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib ArkPrivacyLean

lean_exe refinement_oracle where
  root := `RefinementOracle
