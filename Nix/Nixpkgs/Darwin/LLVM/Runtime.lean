module

public import Nixpkgs.Darwin.LLVM.Linker

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.LLVM

private def rtFlags (binutils : Ref) (bare : Bool) : TemplateAttr :=
  let first := [
    cmakeBool "COMPILER_RT_DEFAULT_TARGET_ONLY" true,
    feature "CMAKE_C_COMPILER_TARGET" "arm64-apple-darwin",
    feature "CMAKE_ASM_COMPILER_TARGET" "arm64-apple-darwin"]
  let standalone := if !bare then [] else
    (["SANITIZERS", "XRAY", "LIBFUZZER", "MEMPROF", "ORC", "PROFILE"].map fun name =>
      cmakeBool ("COMPILER_RT_BUILD_" ++ name) false) ++ [
    cmakeBool "CMAKE_C_COMPILER_WORKS" true, cmakeBool "COMPILER_RT_BAREMETAL_BUILD" true,
    feature "CMAKE_SIZEOF_VOID_P" "8", cmakeBool "CMAKE_CXX_COMPILER_WORKS" true,
    feature "CMAKE_C_FLAGS" "-nodefaultlibs"]
  let darwin := [feature "CMAKE_LIPO" (pkg!"{binutils}/bin/lipo")] ++
    (if bare then [cmakeBool "COMPILER_RT_HAS_G_FLAG" true] else []) ++ [
    feature "DARWIN_osx_ARCHS" "arm64", feature "DARWIN_osx_BUILTIN_ARCHS" "arm64",
    feature "SANITIZER_MIN_OSX_VERSION" "14.0", cmakeBool "COMPILER_RT_ENABLE_IOS" false]
  let disabled := if !bare then [] else [
    cmakeBool "COMPILER_RT_BUILD_CTX_PROFILE" false, cmakeBool "COMPILER_RT_DISABLE_AARCH64_FMV" true]
  .array (first ++ standalone ++ darwin ++ disabled)

private def compilerRt (e : BuildEnv) (files : Files) (p : Inputs) (jq src patch binutils bin : Ref)
    (bare : Bool) : Define Ref :=
  let name := if bare then "compiler-rt" else "compiler-rt-libc"
  let post := (if !bare then "" else r##"substituteInPlace lib/builtins/int_util.c \
  --replace-fail "#include <stdlib.h>" ""
substituteInPlace lib/builtins/clear_cache.c \
  --replace-fail "#include <assert.h>" ""
substituteInPlace lib/builtins/cpu_model/x86.c \
  --replace-fail "#include <assert.h>" ""
"##) ++ r##"substituteInPlace cmake/Modules/AddCompilerRT.cmake \
  --replace-fail 'find_program(CODESIGN codesign)' ""
"##
  let compile := "-DSCUDO_DEFAULT_OPTIONS=delete_size_mismatch=false:dealloc_type_mismatch=false" ++
    if bare then " -Wno-error=implicit-function-declaration" else ""
  let patches := files.runtime.map fun (f : SourceRef) => TemplateAttr.str f
  e.structured (name ++ "-" ++ llvmVersion) (package name llvmVersion ++ [
    ("src", .str src), ("sourceRoot", sourceRoot "compiler-rt" "compiler-rt"),
    ("patches", .array (patches ++ [.str patch])), ("postPatch", .str post),
    ("nativeBuildInputs", inputs [p.cmake, p.python, p.ninja, jq]), ("buildInputs", inputs [p.python]),
    ("cmakeFlags", rtFlags binutils bare), ("preConfigure", .str (include_str "rt-pre-configure.sh")),
    ("postInstall", .str "ln -s \"$out/lib\"/*/* \"$out/lib\"\n")])
    [("NIX_CFLAGS_COMPILE", .str compile), ("NIX_CFLAGS_LINK", .str (pkg!"--ld-path={bin}/bin/ld"))]
    (outputs := ["out", "dev"])

/-- The builtins build uses no libc. The second build uses those builtins,
libSystem and the SDK's libc++. Both select the SDK without propagated tools
in the environment and retain the full SDK as the compiler's fallback. -/
public def runtimes (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) (built : Results)
    (transition : Transition) (minimalSDK expand coreutils grep libcxx jq patchutils : Ref) :
    Define (Ref × Ref) := do
  let src ← subset noCC (← monorepo c.fetchEnv) "compiler-rt" ["cmake", "third-party", "compiler-rt", "llvm"]
  let url := "https://github.com/llvm/llvm-project/commit/3dc4fd6dd41100f051a63642f449b16324389c96.patch?full_index=1"
  let patch ← c.fetchEnv.fetchPatch patchutils url
    ⟨.sha256, "Av6CN95XjdUagIKh3AAjD0UK8r01fDz0cD0BLjZ70dg=", by decide⟩ (relative := "compiler-rt")
  let build (runtime : Option BuildEnv.Runtime) : Define (Ref × Ref) := do
    let bin ← noCC.wrapBinutils c.host.sdk expand (runtime.map (·.libc)) built.binutils
      ⟨coreutils, grep, cctoolsVersion, c.host.bash⟩
    let cc ← noCC.clangWrapper c.host.sdk expand bin built.clang (built.clang.ref "lib") runtime
      ⟨coreutils, grep, llvmVersion, c.host.bash⟩
    let env ← transition.make c.src c.boot.tools "stage-xclang" (some (cc, minimalSDK)) true
    let rt ← compilerRt ⟨c.src, c.host.bash, env⟩ files p jq src patch built.binutils bin runtime.isNone
    return (rt, bin)
  let (basic, _) ← Define.inScope "builtins" (build none)
  Define.inScope "libc" <| build (some ⟨c.host.libSystem, libcxx, basic, true⟩)

end Nixpkgs.Darwin.LLVM
