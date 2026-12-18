import Lake
open Lake DSL

package «cmyk-formal» where
  version := v!"0.1.0"

@[default_target]
lean_lib Cmyk where

lean_exe «cmyk-cert-check» where
  root := `Cmyk.CertChecker
  supportInterpreter := true
  moreLinkArgs := #["-Wl,-no_data_const"]
