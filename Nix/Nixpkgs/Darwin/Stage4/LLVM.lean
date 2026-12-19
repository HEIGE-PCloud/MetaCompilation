module

public import Nixpkgs.Darwin.Stage4.Environment

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage4
public section

/-- LLD is compiled with stage 3. Its source subset is a no-CC runCommand. -/
def lld (c : Context) (files : Files) (p : Previous) : Plan Output := do
  let src ← c.fetchEnv.github "llvm" "llvm-project" s!"llvmorg-{llvmVersion}"
    ⟨.sha256, "pgd8g9Yfvp7abjCCKSmIn1smAROjqtfZaJkaUkBSKW0=", by decide⟩
  let command := nix!"mkdir -p \"$out\"\ncp -r {src}/cmake \"$out\"\ncp -r {src}/lld \"$out\"\nmkdir -p \"$out/libunwind\"\ncp -r {src}/libunwind/include \"$out/libunwind\"\nmkdir -p \"$out/llvm\"\n"
  let noCC : BuildEnv := ⟨c.src, p.bash, p.noCC⟩
  let name := s!"lld-src-{llvmVersion}"
  let subset ← noCC.structured name [
    ("buildCommand", .str command), ("passAsFile", strings ["buildCommand"])] (parallel := true)
  let build : BuildEnv := ⟨c.src, p.bash, p.stdenv⟩
  let dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
  build.structured s!"lld-{llvmVersion}" (package "lld" llvmVersion ++ [
    ("src", .str subset), ("sourceRoot", .str (name ++ "/lld")),
    ("patches", sourcePaths files.lld), ("nativeBuildInputs", inputs [p.cmake, p.ninja]),
    ("buildInputs", inputs [p.llvm, p.xml]),
    ("cmakeFlags", .array [.str (nix!"-DLLD_INSTALL_PACKAGE_DIR:STRING={dev}/lib/cmake/lld"),
      .str (nix!"-DLLVM_TABLEGEN_EXE:STRING={p.tblgen}/bin/llvm-tblgen")])])
    (outputs := ["out", "lib", "dev"])

def llvmBinutils (e : BuildEnv) (llvm lld : Output) : Plan Output :=
  let command := phase (include_str "../phases/llvm-binutils.sh") [("lld", lld), ("llvm", llvm)]
  e.structured s!"llvm-binutils-{llvmVersion}" (package "llvm-binutils" llvmVersion ++ [
    ("preferLocalBuild", flag true), ("passAsFile", strings ["buildCommand"]),
    ("buildCommand", .str command)]) (parallel := true)

end
end Nixpkgs.Darwin.Stage4
