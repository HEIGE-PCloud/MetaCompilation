import Lake

open System Lake DSL

package MetaCompilation where version := v!"0.1.0"

@[default_target] lean_lib Nix where
  srcDir := "Nix"

@[default_target] lean_lib Nixpkgs where
  srcDir := "Nix"

@[default_target] lean_exe metacompilation where
  srcDir := "Nix"
  root := `Main

@[test_driver] lean_exe tests where
  srcDir := "Nix"
  root := `Tests
