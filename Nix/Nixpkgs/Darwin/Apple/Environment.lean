module

public import Nixpkgs.Darwin.Apple.Sources

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Apple
public section

structure Files where
  stage3 : Stage3.Files
  frameworksHook : StorePath
  xcodeHook : StorePath
  xmlHook : StorePath
  copyfile : StorePath
  libutil : StorePath
  libresolv : StorePath
  adv : StorePath
  systemCmds : StorePath
  systemPatch : StorePath
  availabilityPatch : StorePath
  iconv : StorePath
  iconvOptions : StorePath
  iconvPatches : List StorePath
  iconvTest : StorePath
  sbuf : StorePath
  sbufPatch : StorePath
  pbzx : StorePath
  cmakeSetup : StorePath
  cmakeCheck : StorePath
  cmakePrefix : StorePath
  cmakeLibc : StorePath
  cmakeClean : StorePath
  darwinPaths : StorePath
  bsdPaths : StorePath
  xcbuild : List StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let localFile (pkg file : String) := add ("os-specific/darwin/by-name/" ++ pkg ++ "/" ++ file)
  let meson pkg := localFile pkg "meson.build.in"
  let cmake file := add ("by-name/cm/cmake/" ++ file)
  return {
    stage3 := ← Stage3.Files.collect add
    frameworksHook := ← add "by-name/ap/apple-sdk/setup-hooks/add-private-frameworks.sh"
    xcodeHook := ← localFile "xc/xcodeProjectCheckHook" "setup-hook.sh"
    xmlHook := ← add "build-support/setup-hooks/find-xml-catalogs.sh"
    copyfile := ← meson "co/copyfile"
    libutil := ← meson "li/libutil"
    libresolv := ← meson "li/libresolv"
    adv := ← meson "ad/adv_cmds"
    systemCmds := ← meson "sy/system_cmds"
    systemPatch := ← localFile "sy/system_cmds" "patches/conditionalize-security-transition-shims.patch"
    availabilityPatch := ← localFile "av/AvailabilityVersions" "patches/0001-Support-setting-an-upper-bound-on-versions.patch"
    iconv := ← meson "li/libiconv"
    iconvOptions := ← localFile "li/libiconv" "meson.options"
    iconvPatches := ← ["0001-Support-static-module-loading.patch",
      "0002-Fix-ISO-2022-out-of-bounds-write-with-encoded-charac.patch"].mapM (localFile "li/libiconv/patches")
    iconvTest := ← localFile "li/libiconv" "nixpkgs_test.c"
    sbuf := ← meson "li/libsbuf"
    sbufPatch := ← localFile "li/libsbuf" "patches/0001-darwin-compatibility.patch"
    pbzx := ← add "by-name/pb/pbzx/stdin.patch"
    cmakeSetup := ← cmake "setup-hook.sh"
    cmakeCheck := ← cmake "check-pc-files-hook.sh"
    cmakePrefix := ← cmake "nixpkgs-cmake-prefix-path.patch"
    cmakeLibc := ← cmake "add-nixpkgs-libc-paths.patch"
    cmakeClean := ← cmake "remove-impure-search-paths.patch"
    darwinPaths := ← cmake "darwin-binary-paths.patch"
    bsdPaths := ← cmake "darwin-bsd-binary-paths.patch"
    xcbuild := ← ["includes.patch", "Use-system-toolchain-for-usr-bin.patch", "Suppress-unknown-key-warnings.patch",
      "fix-interactive-apps.patch", "fix-no-home-directory-crash.patch", "add-missing-cstdint.patch"].mapM
      fun file => add ("by-name/xc/xcbuild/patches/" ++ file) }

structure Inputs where
  bash : Ref
  libtool : Ref
  perl : Ref
  autoreconfHook : Ref
  unzip : Ref
  unifdef : Ref
  gnused : Ref
  python : Ref
  bison : Ref
  flex : Ref
  ncurses : Ref
  patchutils : Ref
  darwinTools : Ref
  binutils : Ref
  makeBinaryWrapper : Ref
  libpng : Ref
  zlib : Ref
  bzip2 : Ref
  xz : Ref

structure Results where
  adv : Ref
  iconv : Ref
  cmake : Ref
  xcbuild : Ref
  xml : Ref
  openpam : Ref
  resolv : Ref
  sbuf : Ref
  util : Ref
  cups : Ref
  xar : Ref
  pbzx : Ref
  systemCmds : Ref
  xcodeHook : Ref

structure Tools where
  meson : Ref
  ninja : Ref
  xcodeHook : Ref
  openssl : Ref
  pkgConfig : Ref

structure Foundation extends Tools where
  iconv : Ref

/-- mkAppleDerivation compiles a source release with the bootstrap SDK. Its Meson
files are templates shipped with the package, checked against the Xcode project. -/
def mkAppleDerivation (c : Context) (tools : Tools) (r : Release)
    (meson : StorePath) (xcodeHash : String) (fields : Attrs := [])
    (native : List Ref := []) (build : List Ref := []) (env : Attrs := [])
    (outputs := ["out", "dev", "man"]) (options : Option StorePath := none)
    (nativeInstallCheckInputs : List Ref := []) : Define Ref := do
  let template := pkg!"substitute {meson} \"$sourceRoot/meson.build\" --subst-var version\n"
  let postUnpack := match options with
    | none => template
    | some file => template ++ pkg!"cp {file} \"$sourceRoot/\"meson.options\n"
  let deps := native ++ [tools.meson, tools.ninja, tools.xcodeHook] ++ nativeInstallCheckInputs
  c.build r.name r.version (← r.fetch c.fetchEnv) ([
    ("releaseName", .str r.name), ("xcodeProject", .str (r.name ++ ".xcodeproj")),
    ("xcodeHash", .str xcodeHash), ("mesonBuildType", .str "release"),
    ("postUnpack", .str postUnpack), ("nativeBuildInputs", inputs deps),
    ("buildInputs", inputs build)] ++ fields) outputs env (parallel := false)

def privateHeaders (e : BuildEnv) (r : Release) (command : String) (vars : Env) : Define Ref :=
  e.legacy (r.name ++ "-deps-private-headers") [("buildCommand", phase command vars)]

/-- libiconv is needed before gettext, which is used in the autoreconf hook. -/
def foundation (apple : Context) (noCC : BuildEnv) (files : Files)
    (meson ninja openssl atf pkgConfig : Ref) : Define Foundation := do
  let xcodeHook ← noCC.setupHook "xcode-project-check-hook" files.xcodeHook []
    [openssl.prefer "dev"]
  let tools : Tools := {meson, ninja, xcodeHook, openssl, pkgConfig}
  let patch := phase (include_str "phases/libiconv-post-patch.sh") [("test", files.iconvTest)]
  let install := r#"install_name_tool "$out/lib/libiconv.2.dylib" \
  -change '@rpath/libcharset.1.dylib' "$out/lib/libcharset.1.dylib"
"#
  let check := "runHook preInstallCheck\nmeson test --no-rebuild --print-errorlogs --timeout-multiplier=0\nrunHook postInstallCheck\n"
  let iconv ← mkAppleDerivation apple tools .libiconv files.iconv
    "sha256-fg5N+TcpyRnAf2ZKFEL0iJRy+QGs++Jmt6M3SV3oyfU=" [
      ("patches", sourcePaths files.iconvPatches), ("propagatedBuildOutputs", .str "out"),
      ("postPatch", .str patch), ("mesonFlags", strings ["-Dtests=true"]), ("postBuild", .str ""),
      ("postInstall", .str install), ("doInstallCheck", flag true), ("installCheckPhase", .str check)]
    (build := [atf]) (nativeInstallCheckInputs := [pkgConfig]) (outputs := ["out", "dev"])
    (options := some files.iconvOptions) (env := mainProgram "iconv")
  return {toTools := tools, iconv}

end
end Nixpkgs.Darwin.Apple
