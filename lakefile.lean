import Lake

open System Lake DSL

package MetaCompilation where version := v!"0.1.0"

@[default_target] lean_lib MetaCompilation

lean_lib Nix

@[default_target] lean_exe metacompilation where root := `Nix.Main

@[test_driver] lean_exe tests where root := `Nix.Tests
