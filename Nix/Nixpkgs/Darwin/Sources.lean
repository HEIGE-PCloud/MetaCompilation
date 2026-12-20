module

public import Nixpkgs.Template
public import Nixpkgs.Darwin.Mirrors

open Nix
namespace Nixpkgs.Darwin

public def revision := "478c8314389ef60a6286b825d8ab363ab62f73bd"

/-- Fetch source files only. No Nixpkgs package or expression is evaluated. -/
public def sourceRoot : IO System.FilePath := do
  let raw ← IO.Process.run { cmd := "nix", args := #[
    "store", "prefetch-file", "--json", "--unpack", "--name", "source",
    "--expected-hash", "sha256-5srci57zsJ5GoJXaLjCpxTUI/D8FJTt+uDCcC4gMcC0=",
    s!"https://github.com/NixOS/nixpkgs/archive/{revision}.tar.gz"] }
  let json ← IO.ofExcept (Lean.Json.parse raw)
  return ⟨← IO.ofExcept (json.getObjValAs? String "storePath")⟩

public structure WrapperFiles where
  setup : SourceRef
  substitutions : List (String × TemplateString)

/-- All non-derivation inputs to the first two Darwin environments. -/
public structure Sources where
  builder : SourceRef
  setup : SourceRef
  hooks : List SourceRef
  sourceEnv : SourceRef
  defaultBuilder : SourceRef
  fetchBuilder : SourceRef
  mirrors : SourceRef
  substitute : SourceRef
  sdkHook : SourceRef
  patches : List SourceRef
  removePackages : TemplateString
  role : SourceRef
  die : SourceRef
  makeWrapper : SourceRef
  updateConfig : SourceRef
  expand : SourceRef
  ccWrapper : SourceRef
  cc : WrapperFiles
  bintools : WrapperFiles

private def readRemovals (data : Lean.Json) : Except String String := do
  let mut blocks := #[]
  for pkg in ← data.getArr? do
    let name ← pkg.getObjValAs? String "package"
    let mut lines := #[s!"echo \"Removing headers and libraries from {name}\""]
    for (key, base) in [("headers", "usr/include"), ("frameworks", "System/Library/Frameworks"),
        ("libraries", "usr/lib")] do
      if let .ok paths := pkg.getObjVal? key then
        for path in ← Lean.fromJson? (α := List String) paths do
          lines := lines.push s!"rm -rf -- {base}/{path}"
    blocks := blocks.push (String.intercalate "\n" lines.toList ++ "\n")
  return String.intercalate "\n" blocks.toList

/-- Keep source acquisition outside the pure recipe graph. -/
public def Sources.templates {m : Type → Type} [Monad m] (add : String → m SourceRef)
    (mirrors : SourceRef) (removePackages : TemplateString) : m Sources := do
  let generic file := add ("stdenv/generic/" ++ file)
  let support file := add ("build-support/" ++ file)
  let hook file := support ("setup-hooks/" ++ file)
  let sdk file := add ("by-name/ap/apple-sdk/" ++ file)
  let common ← ["utils.bash", "darwin-sdk-setup.bash"].mapM fun file => do
    return (file, (← support ("wrapper-common/" ++ file) : TemplateString))
  let wrapper (dir : String) (extra : List String) : m WrapperFiles := do
    let scripts ← (["add-flags.sh", "add-hardening.sh"] ++ extra).mapM fun file => do
      return (file, (← support (dir ++ file) : TemplateString))
    return ⟨← support (dir ++ "setup-hook.sh"), common ++ scripts⟩
  return {
    builder := ← generic "builder.sh"
    setup := ← generic "setup.sh"
    hooks := ← ["no-broken-symlinks", "audit-tmpdir", "compress-man-pages",
      "make-symlinks-relative", "move-docs", "move-lib64", "move-sbin",
      "move-systemd-user-units", "multiple-outputs", "patch-shebangs", "prune-libtool-files",
      "reproducible-builds", "set-source-date-epoch-to-latest", "strip"].mapM fun h => hook (h ++ ".sh")
    sourceEnv := ← generic "source-stdenv.sh"
    defaultBuilder := ← generic "default-builder.sh"
    fetchBuilder := ← support "fetchurl/builder.sh"
    mirrors
    substitute := ← support "substitute/substitute.sh"
    sdkHook := ← sdk "setup-hooks/sdk-hook.sh"
    patches := ← ["0001-Add-function-definitions-needed-to-build-zlog-in-sys.patch",
      "0002-Add-CF_EXPORT-To-const-symbols.patch"].mapM fun f => sdk ("patches/" ++ f)
    removePackages
    role := ← hook "role.bash"
    die := ← add "by-name/di/dieHook/die.sh"
    makeWrapper := ← hook "make-wrapper.sh"
    updateConfig := ← hook "update-autotools-gnu-config-scripts.sh"
    expand := ← add "by-name/ex/expand-response-params/expand-response-params.c"
    ccWrapper := ← support "cc-wrapper/cc-wrapper.sh"
    cc := ← wrapper "cc-wrapper/" ["add-clang-cc-cflags-before.sh"]
    bintools := ← wrapper "bintools-wrapper/"
      ["add-darwin-ldflags-before.sh", "gnu-binutils-strip-wrapper.sh", "ld-wrapper.sh"]
  }

public def Sources.collect {m : Type → Type} [Monad m] (add : String → m StorePath)
    (mirrors : StorePath) (removePackages : String) : m Sources :=
  templates (fun file => do return .known (← add file)) mirrors removePackages

public def readPackageRemovals (pkgs : System.FilePath) : IO String := do
  let metadata ← IO.FS.readFile (pkgs / "by-name/ap/apple-sdk/metadata/disallowed-packages.json")
  IO.ofExcept ((Lean.Json.parse metadata).bind readRemovals)

public def Sources.load (root : System.FilePath) : IO (StoreDir × Sources) := do
  let dir ← IO.ofExcept (StoreDir.ofRoot root.toString)
  let pkgs := root / "pkgs"
  let removals ← readPackageRemovals pkgs
  let parse (path : String) := IO.ofExcept (StorePath.parse dir path.trimAscii.toString)
  let mirrors ← IO.FS.withTempFile fun h path => do
    h.putStr mirrorsList
    h.flush
    parse (← IO.Process.run {cmd := "nix", args := #["store", "add", "--mode", "text",
      "--name", "mirrors-list", path.toString]})
  let add (file : String) := do
    parse (← IO.Process.run {cmd := "nix-store", args := #["--add", (pkgs / file).toString]})
  return (dir, ← collect add mirrors removals)

end Nixpkgs.Darwin
