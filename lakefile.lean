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

-- Only the opt-in Darwin benchmark links against CommonCrypto.
input_file benchNative where
  path := "Nix" / "bench" / "native.c"

target benchNativeO pkg : FilePath := do
  buildO (pkg.buildDir / "bench-native.o") (← benchNative.fetch)
    #["-I", (← getLeanIncludeDir).toString] #["-O2"]

lean_exe bootstrapBench where
  srcDir := "Nix"
  root := `Benchmark
  moreLinkObjs := #[benchNativeO]

lean_exe syntheticBench where
  srcDir := "Nix"
  root := `Synthetic
  moreLinkObjs := #[benchNativeO]
