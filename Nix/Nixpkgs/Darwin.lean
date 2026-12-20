module

public import Nixpkgs.Darwin.Compiler
public import Nixpkgs.Darwin.Packages
public import Nixpkgs.PackageSet

open Nix
namespace Nixpkgs.Darwin

public def BuildEnv.libSystem (e : BuildEnv) :=
  e.legacy "libSystem-B" [("pname", "libSystem"), ("version", "B"),
    ("buildCommand", "mkdir -p \"$out/include\" \"$out/lib\"\n")]

public def BuildEnv.updateConfig (e : BuildEnv) (config : Ref) :=
  e.setupHook "update-autotools-gnu-config-scripts-hook" e.src.updateConfig [("gnu_config", config)]

public structure BootstrapOf (α : Type) where
  tools : α
  stage0 : α
  noCC : α
  toolchain : ToolchainOf α
  libSystem : α
  llvm : α
  clang : α
  libcxx : α
  rt : α
  binutils : α
  bintools : α
  guess : α
  sub : α
  stage1 : α

public abbrev Bootstrap := BootstrapOf Output
public abbrev BootRefs := BootstrapOf Ref

public def BootstrapOf.cc (b : BootstrapOf α) := b.toolchain.cc

public def BootstrapOf.mapM [Monad m] (b : BootstrapOf α) (f : α → m β) :
    m (BootstrapOf β) := do
  let t := b.toolchain
  return {
    tools := ← f b.tools, stage0 := ← f b.stage0, noCC := ← f b.noCC
    toolchain := ⟨← f t.cc, ← f t.sdk, ← f t.locale, ← f t.updateConfig, ← f t.config⟩
    libSystem := ← f b.libSystem, llvm := ← f b.llvm, clang := ← f b.clang
    libcxx := ← f b.libcxx, rt := ← f b.rt, binutils := ← f b.binutils
    bintools := ← f b.bintools, guess := ← f b.guess, sub := ← f b.sub, stage1 := ← f b.stage1 }

public instance : Coe Bootstrap BootRefs := ⟨fun b => Id.run (b.mapM fun o => pure (.known o))⟩

/-- Declare the seeds, compiler and first compiler-equipped environment.
All these values are graph references, including the Clang library. -/
public def initial (src : Sources) : Define BootRefs := Define.inScope "stage0" do
  let unpack ← seed "unpack"
    ⟨.sha256, "mzql+dmvqtn663HvzWZORA8f9d9RPShwPJNIk9VGEvU=", by decide⟩ true
  let archive ← seed "bootstrap-tools.tar.xz"
    ⟨.sha256, "i+KwTIY6P3dKfNmE42BWC9+qUomoDxazO50uvrzNlpE=", by decide⟩ false
  let tools ← Define.named "tools" (bootstrapTools unpack archive)
  let stage0 ← Define.named "stdenv" (environment src tools "bootstrap-stage0-stdenv-darwin")
  let noCC ← environment src tools "bootstrap-stage0-stdenv-darwin-no-cc"
  let stage : BuildEnv := ⟨src, tools, stage0⟩
  let e : BuildEnv := ⟨src, tools, noCC⟩
  let locale ← stage.legacy "bootstrap-stage0-locale" [("buildCommand", "mkdir -p $out/share/locale\n")]
  let libSystem ← e.libSystem
  let guess ← stage.configFile "config.guess"
    ⟨.sha256, "ZByuPAx0xJNU0+3gCfP+vYD+vhUBp3wdn6yNQsxFtss=", by decide⟩
  let sub ← stage.configFile "config.sub"
    ⟨.sha256, "/jovMvuv9XhIcyVJ9I2YP9ZSYCTsLw9ancdcL0NZo6Y=", by decide⟩
  let config ← stage.gnuConfig guess sub
  let update ← e.updateConfig config
  let die ← e.setupHook "die-hook" src.die
  let wrapper ← e.setupHook "make-shell-wrapper-hook" src.makeWrapper [("shell", shell tools)] [die]
  let llvm ← stage.llvm
  let clang ← Define.named "clang" stage.clang
  let rt ← stage.compilerRt
  let libcxx ← stage.libcxx
  let headers ← e.headers (← stage.headerSource)
  let sdk ← e.appleSDK (← stage.sdkSource) (← e.sdkHook) headers llvm
  let expand ← stage.expandParams (some sdk)
  let binutils ← e.binutils clang llvm wrapper
  let bintools ← e.wrapBinutils sdk expand libSystem binutils
  let cc ← e.wrapClang sdk expand libSystem bintools clang (clang.ref "lib") libcxx rt
  let toolchain : Toolchain := ⟨cc, sdk, locale, update, config⟩
  let stage1 ← environment src tools "bootstrap-stage1-stdenv-darwin" (some toolchain)
  return {
    tools := tools, stage0, noCC, toolchain, stage1, guess, sub, llvm, clang, libcxx,
    rt, libSystem, bintools, binutils }

/-- Standalone projection of the same definitions used in the full graph. -/
public def plan (src : Sources) : Except String (Plan (Except String Bootstrap)) := do
  let (refs, defs) := (initial src).run {}
  let graph ← defs.graph
  let .node root .. := refs.stage1 | throw "expected a stage-1 producer"
  graph.project (← defs.name root) fun get => refs.mapM (Ref.resolve fun key => defs.name key >>= get)

public def Bootstrap.packages (b : Bootstrap) (dir : StoreDir) : PackageSet :=
  .ofStdEnv dir { system, shell := nix!"{b.tools}/bin/bash", stdenv := b.stage1 }

public def bootstrap : IO (StoreDir × Bootstrap) := do
  let (dir, src) ← Sources.load (← sourceRoot)
  let jobs ← IO.ofExcept (plan src)
  return (dir, ← IO.ofExcept (← jobs.run (Nix.register dir)))

end Nixpkgs.Darwin
