module

public import Nixpkgs.Darwin.Compiler
public import Nixpkgs.Darwin.Packages
public import Nixpkgs.PackageSet

open Nix
namespace Nixpkgs.Darwin

public def BuildEnv.libSystem (e : BuildEnv) :=
  e.legacy "libSystem-B" [("pname", "libSystem"), ("version", "B"),
    ("buildCommand", "mkdir -p \"$out/include\" \"$out/lib\"\n")]

public def BuildEnv.updateConfig (e : BuildEnv) (config : Output) :=
  e.setupHook "update-autotools-gnu-config-scripts-hook" e.src.updateConfig [("gnu_config", config)]

private def graph (src : Sources) : Graph :=
  let build (env : String) (deps : List String) (make : BuildEnv → Builder deps.length) :=
    Node.recipe ("tools" :: env :: deps) fun tools stdenv => make ⟨src, tools, stdenv⟩
  let stage := build "stage0"
  let noCC := build "noCC"
  fun key => match key with
  | "unpack" => some <| .leaf fun _ => seed "unpack"
      ⟨.sha256, "mzql+dmvqtn663HvzWZORA8f9d9RPShwPJNIk9VGEvU=", by decide⟩ true
  | "archive" => some <| .leaf fun _ => seed "bootstrap-tools.tar.xz"
      ⟨.sha256, "i+KwTIY6P3dKfNmE42BWC9+qUomoDxazO50uvrzNlpE=", by decide⟩ false
  | "tools" => some <| .two "unpack" "archive" bootstrapTools
  | "stage0" => some <| .one "tools" fun t => environment src t "bootstrap-stage0-stdenv-darwin"
  | "noCC" => some <| .one "tools" fun t => environment src t "bootstrap-stage0-stdenv-darwin-no-cc"
  | "locale" => some <| stage [] fun e =>
      e.legacy "bootstrap-stage0-locale" [("buildCommand", "mkdir -p $out/share/locale\n")]
  | "libSystem" => some <| noCC [] BuildEnv.libSystem
  | "guess" => some <| stage [] fun e => e.configFile "config.guess"
      ⟨.sha256, "ZByuPAx0xJNU0+3gCfP+vYD+vhUBp3wdn6yNQsxFtss=", by decide⟩
  | "sub" => some <| stage [] fun e => e.configFile "config.sub"
      ⟨.sha256, "/jovMvuv9XhIcyVJ9I2YP9ZSYCTsLw9ancdcL0NZo6Y=", by decide⟩
  | "config" => some <| stage ["guess", "sub"] BuildEnv.gnuConfig
  | "update" => some <| noCC ["config"] BuildEnv.updateConfig
  | "die" => some <| noCC [] fun e => e.setupHook "die-hook" src.die
  | "makeWrapper" => some <| noCC ["die"] fun e die =>
      e.setupHook "make-shell-wrapper-hook" src.makeWrapper [("shell", shell e.tools)] [die]
  | "sdkSource" => some <| stage [] BuildEnv.sdkSource
  | "sdkHook" => some <| noCC [] BuildEnv.sdkHook
  | "headerSource" => some <| stage [] BuildEnv.headerSource
  | "headers" => some <| noCC ["headerSource"] BuildEnv.headers
  | "sdk" => some <| noCC ["sdkSource", "sdkHook", "headers", "llvm"] BuildEnv.appleSDK
  | "expand" => some <| stage ["sdk"] fun e sdk => e.expandParams (some sdk)
  | "llvm" => some <| stage [] BuildEnv.llvm
  | "clang" => some <| stage [] BuildEnv.clang
  | "rt" => some <| stage [] BuildEnv.compilerRt
  | "libcxx" => some <| stage [] BuildEnv.libcxx
  | "binutils" => some <| noCC ["clang", "llvm", "makeWrapper"] BuildEnv.binutils
  | "bintools" => some <| noCC ["sdk", "expand", "libSystem", "binutils"] fun e sdk expand libc bin =>
      e.wrapBinutils sdk expand libc bin
  | _ => none

public structure Bootstrap where
  tools : Output
  stage0 : Output
  noCC : Output
  toolchain : Toolchain
  libSystem : Output
  llvm : Output
  clang : Output
  libcxx : Output
  rt : Output
  binutils : Output
  bintools : Output
  guess : Output
  sub : Output
  stage1 : Output

public def Bootstrap.cc (b : Bootstrap) := b.toolchain.cc

/-- Stage 0 provides the tools used to construct the first environment with
a compiler. The Clang wrapper needs both of the producer's named outputs. -/
public def plan (src : Sources) : Except String (Plan (Except String Bootstrap)) := do
  let program ← ((graph src).schedule ["tools", "stage0", "noCC", "sdk", "expand", "libSystem",
    "bintools", "binutils", "llvm", "clang", "libcxx", "rt", "locale", "update", "config", "guess", "sub"]).mapError toString
  return do
    let [tools, stage0, noCC, sdk, expand, libc, binutils, rawBin, llvm, clang, libcxx, rt, locale, update, config, guess, sub]
        ← program.toPlan | return .error "unexpected Darwin bootstrap selection"
    let some lib := clang.select? "lib" | return .error "bootstrap Clang is missing its lib output"
    let e : BuildEnv := ⟨src, tools, noCC⟩
    let cc ← e.wrapClang sdk expand libc binutils clang lib libcxx rt
    let toolchain : Toolchain := ⟨cc, sdk, locale, update, config⟩
    let stage1 ← environment src tools "bootstrap-stage1-stdenv-darwin"
      (some toolchain)
    return .ok {
      tools, stage0, noCC, toolchain, stage1, guess, sub, llvm, clang, libcxx, rt,
      libSystem := libc, bintools := binutils, binutils := rawBin }

public def Bootstrap.packages (b : Bootstrap) (dir : StoreDir) : PackageSet :=
  .ofStdEnv dir { system, shell := shell b.tools, stdenv := b.stage1 }

public def bootstrap : IO (StoreDir × Bootstrap) := do
  let (dir, src) ← Sources.load (← sourceRoot)
  let jobs ← IO.ofExcept (plan src)
  return (dir, ← IO.ofExcept (← jobs.run (Nix.register dir)))

end Nixpkgs.Darwin
