module

public import Nixpkgs.Darwin.Environment

open Nix
namespace Nixpkgs.Darwin.BuildEnv

public def clang (e : BuildEnv) : Plan Output :=
  e.legacy "bootstrap-stage0-clang" [("version", "boot"),
    ("buildCommand", phase (include_str "phases/clang.sh") [("tools", e.tools)])] ["lib"]

public def llvm (e : BuildEnv) : Plan Output :=
  e.legacy "bootstrap-stage0-llvm" [
    ("buildCommand", phase (include_str "phases/llvm.sh") [("tools", e.tools)])] ["lib"]

public def compilerRt (e : BuildEnv) : Plan Output :=
  e.legacy "bootstrap-stage0-compiler-rt" [("buildCommand",
    nix!"mkdir -p $out/lib $out/share\nln -s {e.tools}/lib/libclang_rt* $out/lib\nln -s {e.tools}/lib/darwin       $out/lib\n")]

public def libcxx (e : BuildEnv) : Plan Output :=
  e.legacy "bootstrap-stage0-libcxx" [("buildCommand",
    nix!"mkdir -p $out/lib $out/include\nln -s {e.tools}/lib/libc++.dylib $out/lib\nln -s {e.tools}/include/c++      $out/include\n")]

public def binutils (e : BuildEnv) (clang llvm hook : Output) : Plan Output :=
  -- Preserve whitespace from empty conditional sections in the upstream script.
  let command := phase ((include_str "phases/binutils.sh") ++ "\n\n\n")
    [("space", " "), ("tools", e.tools), ("clang", clang), ("llvm", llvm)]
  e.structured "cctools-binutils-darwin-boot" (package "cctools-binutils-darwin" "boot" ++ [
    ("buildCommand", .str command), ("nativeBuildInputs", paths [hook])])

public structure WrapperTools where
  coreutils : Output
  grep : Output
  version : String
  runtimeShell : Output

private def wrapper (e : BuildEnv) (name : String) (files : WrapperFiles)
    (sdk expand : Output) (libc : BuildString) (install fixup : String) (vars : Env)
    (tools : WrapperTools) (env : Attrs) (fields : Attrs := []) : Plan Output :=
  let substitutions := [("libSystem", (libc : BuildString))] ++ vars ++ files.substitutions
  let attrs : Attrs := [
    ("preferLocalBuild", flag true), ("dontBuild", flag true), ("dontConfigure", flag true),
    ("setupHooks", .array [.str e.src.role, .str files.setup]), ("unpackPhase", .str "src=$PWD\n"),
    ("installPhase", .str (phase install substitutions)), ("postFixup", .str (phase fixup substitutions))]
  let common : Attrs := [
    ("coreutils_bin", .str tools.coreutils), ("gnugrep_bin", .str tools.grep), ("shell", .str (shell tools.runtimeShell)),
    ("darwinMinVersion", .str "14.0"), ("darwinMinVersionVariable", .str "MACOSX_DEPLOYMENT_TARGET"),
    ("default_hardening_flags_str", .str "bindnow format fortify fortify3 libcxxhardeningfast pic relro stackclashprotection stackprotector strictflexarrays1 strictoverflow zerocallusedregs"),
    ("expandResponseParams", .str (nix!"{expand}/bin/expand-response-params")), ("fallback_sdk", .str sdk),
    ("libc_bin", .str libc), ("libc_dev", .str libc), ("libc_lib", .str libc),
    ("mktemp", .str (nix!"{tools.coreutils}/bin/mktemp")), ("rm", .str (nix!"{tools.coreutils}/bin/rm")),
    ("suffixSalt", .str "arm64_apple_darwin")]
  e.structured (name ++ "-" ++ tools.version) (package name tools.version ++ attrs ++ fields)
    (env ++ common) (parallel := true)

public def wrapBinutils (e : BuildEnv) (sdk expand : Output) (libc : Option Output) (binutils : Output)
    (tools : WrapperTools := ⟨e.tools, e.tools, "boot", e.tools⟩) : Plan Output :=
  let linker := if libc.isSome then include_str "LLVM/dynamic-linker.sh" else ""
  let fixup := (include_str "phases/fixup-bintools.sh").replace "@dynamic-linker@" linker
  let lib : BuildString := match libc with | some o => o | none => ""
  e.wrapper "cctools-binutils-darwin-wrapper" e.src.bintools sdk expand lib
    (include_str "phases/install-bintools.sh") fixup
    [("binutils", binutils)] tools [
      ("wrapperName", .str "BINTOOLS_WRAPPER"), ("bintools_bin", .str binutils),
      ("darwinPlatform", .str "macos"), ("darwinSdkVersion", .str "14.4"),
      ("dynamicLinker", .str (if libc.isSome then "/usr/lib/dyld" else "")), ("targetPrefix", .str "")]

/-- compiler-rt is first built without a C library, then with libSystem and
the previous compiler-rt's builtins. Only the final runtime ships share/. -/
public structure Runtime where
  libc : Output
  libcxx : Output
  rt : Output
  builtinsOnly : Bool := false

public def clangWrapper (e : BuildEnv) (sdk expand binutils clang : Output) (clangLib : BuildString)
    (runtime : Option Runtime) (tools : WrapperTools) (program := "clang") : Plan Output :=
  let (libc, libcxx, rt, deps, links) : BuildString × BuildString × BuildString × List Output × String :=
    match runtime with
    | none => ("", "", "", [], "echo  >> $out/nix-support/cc-cflags")
    | some r =>
      let links := if r.builtinsOnly then
        r##"ln -s "@compilerRt@/lib" "$rsrc/lib"
echo -rtlib=compiler-rt -Wno-unused-command-line-argument -B@compilerRt@/lib >> $out/nix-support/cc-cflags; echo  >> $out/nix-support/cc-ldflags"##
        else include_str "LLVM/runtime-links.sh"
      (r.libc, r.libcxx, r.rt, [r.libcxx, (r.rt.select? "dev").getD r.rt], links)
  let withLib (s : String) := if runtime.isSome then s else ""
  let fixup := (((include_str "phases/fixup-cc.sh").trimAsciiEnd.toString.replace "@libc-flags@"
    (withLib (include_str "LLVM/libc-flags.sh"))).replace "@libcxx-ldflags@"
    (withLib (include_str "LLVM/libcxx-ldflags.sh"))).replace "@runtime-links@" links
  let unsupported : BuildString := if tools.version == "boot" then
    "fortify3 pacret shadowstack stackclashprotection zerocallusedregs"
    else "fortify3 shadowstack pacret stackclashprotection"
  e.wrapper (program ++ "-wrapper") e.src.cc sdk expand libc
    (include_str "phases/install-cc.sh") fixup
    [("clang", clang), ("clangLib", clangLib), ("libcxx", libcxx), ("compilerRt", rt),
     ("unsupported", unsupported)] tools [
      ("wrapperName", .str "CC_WRAPPER"), ("NIX_MAIN_PROGRAM", .str program),
      ("bintools", .str binutils), ("cc", .str clang), ("darwinPlatformForCC", .str "macos"),
      ("isClang", flag true), ("isFlang", flag false), ("useMacroPrefixMap", flag true)] [
      ("depsTargetTargetPropagated", paths deps), ("dontCheckForBrokenSymlinks", flag true),
      ("propagatedBuildInputs", paths [binutils]), ("isArocc", flag false), ("wrapper", .str e.src.ccWrapper)]

public def wrapClang (e : BuildEnv) (sdk expand libc binutils clang clangLib libcxx rt : Output)
    (tools : WrapperTools := ⟨e.tools, e.tools, "boot", e.tools⟩) (program := "bootstrap-stage0-clang") :
    Plan Output :=
  e.clangWrapper sdk expand binutils clang clangLib (some {libc, libcxx, rt}) tools program

end Nixpkgs.Darwin.BuildEnv
