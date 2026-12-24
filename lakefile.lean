import Lake

open System Lake DSL

package MetaCompilation where version := v!"0.1.0"

@[default_target] lean_lib MetaCompilation where
  roots := #[`MetaCompilation.Program, `MetaCompilation.Runtime]

@[default_target] lean_lib MLIR where
  srcDir := "MLIR"

@[default_target] lean_lib Sys where
  srcDir := "Sys"

@[default_target] lean_lib SysMLIR where
  srcDir := "Sys"
  roots := #[`Sys.Target.MLIR]

@[default_target] lean_lib Nix where
  srcDir := "Nix"

@[default_target] lean_lib Nixpkgs where
  srcDir := "Nix"

@[default_target] lean_exe metacompilation where
  srcDir := "Nix"
  root := `Main

@[test_driver] lean_exe tests where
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

lean_exe generateCatalog where
  srcDir := "Nix"
  root := `Generate

target catalogSource pkg : FilePath := do
  let file := pkg.buildDir / "generated" / "GeneratedCatalog.lean"
  buildFileAfterDep file (← generateCatalog.fetch) (fun gen => do
    createParentDirs file
    proc {cmd := gen.toString, args := #[file.toString]}) (text := true)

lean_lib GeneratedCatalog where
  srcDir := ".lake/build/generated"
  needs := #[catalogSource]

lean_lib BenchSupport where
  srcDir := "Nix"

lean_exe specialized where
  srcDir := "Nix"
  root := `Specialized
  moreLinkObjs := #[benchNativeO]

lean_exe catalogTests where
  srcDir := "Nix"
  root := `CatalogTests

lean_lib SyntheticModel where
  srcDir := "Nix"

lean_lib SyntheticSupport where
  srcDir := "Nix"

lean_exe generateSynthetic where
  srcDir := "Nix"
  root := `GenerateSynthetic

input_file syntheticCases where
  path := "Nix" / "bench" / "synthetic.py"

target syntheticSource pkg : FilePath := do
  let file := pkg.buildDir / "generated" / "GeneratedSynthetic.lean"
  let inputs := (← generateSynthetic.fetch).zipWith Prod.mk (← syntheticCases.fetch)
  buildFileAfterDep file inputs (fun (gen, _) => do
    createParentDirs file
    proc {cmd := gen.toString, args := #[file.toString]}) (text := true)

lean_lib GeneratedSynthetic where
  srcDir := ".lake/build/generated"
  needs := #[syntheticSource]

lean_exe specializedSynthetic where
  srcDir := "Nix"
  root := `SpecializedSynthetic
  moreLinkObjs := #[benchNativeO]

lean_exe mlirExample where
  srcDir := "MLIR"
  root := `EmitExample

lean_exe sysExample where
  srcDir := "Sys"
  root := `EmitSysExample
