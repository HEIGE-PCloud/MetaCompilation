module

public import Nixpkgs.Darwin.LLVM.Files

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.LLVM
public section

private def pluginHeader (fetch noCC : BuildEnv) : Define Ref := do
  let name := "binutils-with-gold-2.46.tar.bz2"
  let src ← fetch.fetch name ["mirror://gnu/binutils/" ++ name]
    ⟨.sha256, "uMmj15bcCw6OqTXcJMXI1vNF6xd62lrGpbESLHfWIVg=", by decide⟩
  runCommand noCC "libbfd-plugin-api-header" (phase r#"mkdir -p $out
tar --directory=$out \
--extract \
--file=@src@ \
--strip-components=1 \
  --wildcards '*'/include/plugin-api.h
"# [("src", src)])

def tablegen (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) (repo : Ref) :
    Define Ref := do
  let src ← subset noCC repo "llvm-tblgen" ["cmake", "third-party", "llvm", "clang", "clang-tools-extra", "mlir"]
  let targets := strings ["clang-tblgen", "llvm-tblgen", "clang-tidy-confusable-chars-gen", "mlir-tblgen"]
  let patch := pkg!"(\n  cd ../clang\n  chmod u+rwX -R .\n  for p in {files.clangDirs}\n  do\n    patch -p1 < $p\n  done\n)\n"
  c.build "llvm-tblgen" llvmVersion src [
    ("sourceRoot", sourceRoot "llvm-tblgen" "llvm"), ("patches", sourcePaths (files.common ++ files.fixes)),
    ("postPatch", .str patch), ("nativeBuildInputs", inputs [p.cmake, p.ninja, p.python, p.update]),
    ("cmakeFlags", strings ["-DLLVM_ENABLE_PROJECTS=llvm;clang;clang-tools-extra;mlir"]),
    ("ninjaFlags", targets), ("targets", targets),
    ("installPhase", .str "mkdir -p $out/bin\ncp \"${targets[@]/#/bin/}\" $out/bin\n")] (parallel := false)

-- Nix placeholders for outputs named dev and lib.
private def dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
private def libOut := "/0sra2y18lr3h6j58qjm0w46yv36h1wjmilb09n8aimdpivdymscx"
private def outputs := ["out", "lib", "dev", "python"]

def libllvm (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) (repo tblgen : Ref) :
    Define Ref := do
  let src ← subset noCC repo "llvm" ["llvm", "cmake", "third-party"] (polly := true)
  let header ← pluginHeader c.fetchEnv noCC
  let flags := TemplateAttr.array [
    feature "LLVM_INSTALL_PACKAGE_DIR" (dev ++ "/lib/cmake/llvm"), cmakeBool "LLVM_ENABLE_RTTI" true,
    cmakeBool "LLVM_LINK_LLVM_DYLIB" true, feature "LLVM_TABLEGEN" (pkg!"{tblgen}/bin/llvm-tblgen"),
    cmakeBool "LLVM_INSTALL_UTILS" true, cmakeBool "LLVM_BUILD_TESTS" p.checks.isSome,
    cmakeBool "LLVM_ENABLE_FFI" true, feature "LLVM_HOST_TRIPLE" "arm64-apple-darwin",
    feature "LLVM_DEFAULT_TARGET_TRIPLE" "arm64-apple-darwin", cmakeBool "LLVM_ENABLE_DUMP" true,
    cmakeBool "LLVM_ENABLE_TERMINFO" true, cmakeBool "LLVM_INCLUDE_TESTS" p.checks.isSome,
    feature "LLVM_BINUTILS_INCDIR" (pkg!"{header}/include"), cmakeBool "LLVM_ENABLE_LIBCXX" true,
    cmakeBool "CAN_TARGET_i386" false]
  let (python, check) := match p.checks with
    | some (python, sysctl, which) => (python, [which, sysctl])
    | none => (p.python, [])
  let postPatch := phase (include_str "llvm-post-patch.sh") [("darwinTools", p.darwinTools)]
  let version := phase (include_str "llvm-post-configure.sh")
    (("release_version", (llvmVersion : TemplateString)) ::
      ["major", "minor", "patch"].zip ((llvmVersion.splitOn ".").map fun (s : String) => (s : TemplateString)))
  let post := phase (include_str "llvm-post-install.sh") [("version", llvmVersion)]
  let harden := (hardening "shadowstack").filter (·.1 != "hardeningDisable")
  c.build "llvm" llvmVersion src (harden ++ [
    ("sourceRoot", sourceRoot "llvm" "llvm"), ("requiredSystemFeatures", strings ["big-parallel"]),
    ("hardeningDisable", strings ["trivialautovarinit", "shadowstack"]),
    ("patches", sourcePaths (files.common ++ files.polly ++ files.fixes)),
    ("nativeBuildInputs", inputs ([p.cmake, p.update, python, p.ninja] ++ check)),
    ("buildInputs", inputs [p.xml, p.ffi, p.python]), ("propagatedBuildInputs", inputs [p.ncurses, p.zlib]),
    ("postPatch", .str postPatch), ("cmakeBuildType", .str "Release"), ("cmakeFlags", flags),
    ("preConfigure", .str "cmakeFlagsArray+=(\n  -DLLVM_LIT_ARGS=\"--verbose -j${NIX_BUILD_CORES}\"\n)\n"),
    ("postConfigure", .str version), ("postInstall", .str post), ("doCheck", flag p.checks.isSome),
    ("checkTarget", .str "check-all")]) outputs
    [("GTEST_FILTER", .str "-ProgramEnvTest.TestExecuteEmptyEnvironment")] false

def libclang (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) (repo tblgen llvm : Ref) :
    Define Ref := do
  let src ← subset noCC repo "clang" ["cmake", "clang", "clang-tools-extra"]
  let fix ← noCC.setupHook "fix-darwin-dylib-names-hook" files.dylibHook [("targetPrefix", "")]
  let gold ← PkgConfig.replace noCC "clang-at-least-16-LLVMgold-path.patch" files.gold
    [("libllvmLibdir", pkg!"{llvm.ref "lib"}/lib")]
  let flags := TemplateAttr.array [
    feature "CLANG_INSTALL_PACKAGE_DIR" (dev ++ "/lib/cmake/clang"), cmakeBool "CLANGD_BUILD_XPC" false,
    cmakeBool "LLVM_ENABLE_RTTI" true, cmakeBool "LLVM_INCLUDE_TESTS" false,
    feature "LLVM_TABLEGEN_EXE" (pkg!"{tblgen}/bin/llvm-tblgen"),
    feature "CLANG_TABLEGEN" (pkg!"{tblgen}/bin/clang-tblgen"),
    feature "CLANG_TIDY_CONFUSABLE_CHARS_GEN" (pkg!"{tblgen}/bin/clang-tidy-confusable-chars-gen"),
    feature "LLVM_DIR" (pkg!"{llvm.ref "dev"}/lib/cmake/llvm"),
    feature "CLANG_RESOURCE_DIR" (libOut ++ "/lib/clang/21")]
  c.build "clang" llvmVersion src [
    ("sourceRoot", sourceRoot "clang" "clang"), ("requiredSystemFeatures", strings ["big-parallel"]),
    ("patches", .array [.str files.purity, .str files.clangDirs, .str gold]),
    ("nativeBuildInputs", inputs [p.cmake, p.python, p.ninja, fix]),
    ("buildInputs", inputs [p.xml, llvm, p.python]), ("cmakeFlags", flags),
    ("postPatch", .str (phase (include_str "clang-post-patch.sh") [("llvm", llvm.ref "lib")])),
    ("separateDebugInfo", flag true), ("postInstall", .str (include_str "clang-post-install.sh"))]
    outputs (mainProgram "clang") false

end
end Nixpkgs.Darwin.LLVM
