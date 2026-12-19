module

public import Nixpkgs.Darwin.LLVM.Files

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.LLVM
public section

private def apple := "apple-oss-distributions"

/-- The Darwin ld64 recipe brings back tools removed from newer releases
and builds a private copy of libtapi against upstream LLVM. -/
def linker (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) (llvm : Output) :
    Plan Output := do
  let version := "957.1"
  let ld (ver : String) (hash : Hash) := c.fetchEnv.github apple "ld64" ("ld64-" ++ ver) hash (tag := true)
  let src ← ld version ⟨.sha256, "KUkEKz2jQq815ls25u0JMYmad4cN9PS/nC3E5eV19co=", by decide⟩
  let dyld ← ld "762" ⟨.sha256, "UIq/fwO40vk8yvoTfx+UlLhnuzkI0Ih+Ym6W/BwnP0s=", by decide⟩
  let checker ← ld "954.16" ⟨.sha256, "CVIyL2J9ISZnI4+r+wp4QtOb3+3Tmz2z2Z7/qeRqHS0=", by decide⟩
  let tapi ← c.fetchEnv.github apple "tapi" "tapi-1600.0.11.8"
    ⟨.sha256, "87AQZrCmZHv3lbfUnw0j17H4cP+GN5g0D6zhdT4P56Y=", by decide⟩
    (tag := true) (name := "tapi-src")
  let xcode ← noCC.setupHook "xcode-project-check-hook" files.xcodeHook [] [(p.ssl.select? "dev").getD p.ssl]
  let pre := phase (include_str "ld-pre-patch.sh") [("dyldinfo", dyld), ("machochecker", checker), ("tapi", tapi)]
  let check := phase (include_str "ld-check.sh") [("llvm", llvm.ref "lib")]
  c.build "ld64" version src (hardening "libcxxhardeningfast" ++ [
    ("strictDeps", flag false), ("patches", sourcePaths files.ld64), ("prePatch", .str pre),
    ("xcodeHash", .str "sha256-b0KCdHkMWsdOb68LB8B2rbZPAQma8AOnGUGQNvHOnV0="),
    ("xcodeProject", .str "ld64.xcodeproj"),
    ("nativeBuildInputs", inputs [p.cmake, xcode, p.meson, p.ninja, p.ssl, p.pkgConfig]),
    ("buildInputs", inputs [llvm, p.xml, p.ssl, p.xar]),
    ("dontUseCmakeConfigure", flag true), ("mesonBuildType", .str "release"),
    ("mesonFlags", .array [.str "-Db_ndebug=if-release", .str "-Ddefault_library=shared",
      .str (nix!"-Dlibllvm_path={llvm.ref "lib"}")]),
    ("doInstallCheck", flag p.checks.isSome), ("installCheckPhase", .str check),
    ("postInstall", .str (include_str "ld-post-install.sh"))])
    ["out", "dev", "lib"] (mainProgram "ld") false

def cctoolsVersion := "1010.6"

def cctools (c : Context) (files : Files) (p : Inputs) (llvm clang ld : Output) : Plan Output := do
  let src ← c.fetchEnv.github apple "cctools" ("cctools-" ++ cctoolsVersion)
    ⟨.sha256, "JiKCP6U+xxR4mk4TXWv/mEo9Idg+QQqUYmB/EeRksCE=", by decide⟩
  let xnu ← c.fetchEnv.github apple "xnu" "xnu-7195.50.7.100.1"
    ⟨.sha256, "uHmAOm6k9ZXWfyqHiDSpm+tZqUbERlr6rXSJ4xNACkM=", by decide⟩ (name := "xnu-src")
  let unpack := phase (include_str "cctools-post-unpack.sh") [("xnu", xnu)]
  let patch := phase (include_str "cctools-post-patch.sh") [
    ("build", files.mesonBuild), ("options", files.mesonOptions), ("clang", clang),
    ("gas", "/0wwlh7n8ls27cl7qflsc8q5s1aqlgld31lg25zrqyri9v273ac7j"),
    ("ld", ld), ("xar", p.xar.ref "lib"), ("llvm", llvm.ref "lib")]
  c.build "cctools" cctoolsVersion src [
    ("xcodeHash", .str "sha256-5RBbGrz1UKV0wt2Uk7RIHdfgWH8sgw/jy7hfTVrtVuM="),
    ("postUnpack", .str unpack), ("patches", sourcePaths files.cctools), ("postPatch", .str patch),
    ("nativeBuildInputs", inputs [p.meson, p.ninja, p.ssl]), ("buildInputs", inputs [ld, llvm]),
    ("mesonBuildType", .str "release"), ("mesonFlags", strings ["-Db_ndebug=if-release"]),
    ("postInstall", .str (include_str "cctools-post-install.sh"))]
    ["out", "dev", "man", "gas", "libtool"] (parallel := false)

def binutils (e : BuildEnv) (llvm clang ld tools hook : Output) : Plan Output :=
  let template := (include_str "../phases/binutils.sh").replace "@tools@/bin/ld" "@ld@/bin/ld"
  let command := phase (template ++ "\n\n\n")
    [("space", " "), ("ld", ld), ("tools", tools), ("clang", clang), ("llvm", llvm)]
  e.structured ("cctools-binutils-darwin-" ++ cctoolsVersion)
    (package "cctools-binutils-darwin" cctoolsVersion ++ [
      ("buildCommand", .str command), ("nativeBuildInputs", paths [hook])])

end
end Nixpkgs.Darwin.LLVM
