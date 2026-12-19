module

public import Nixpkgs.Darwin.Apple
public import Nixpkgs.Darwin.SDK.Plist

open Nix
namespace Nixpkgs.Darwin.SDK
public section

structure Sources where
  sdk : Output
  latest : Output
  symbolication : Output

/-- Re-extract the SDK with the rebuilt cpio and pbzx. The newer source
release is used only for the libc++ headers and text-based stubs. -/
def fetch (e : BuildEnv) (cpio pbzx : Output) : Plan Sources := do
  let sdk ← e.sdk14 cpio pbzx
  let url := "https://swcdn.apple.com/content/downloads/58/48/082-83364-A_KCEBOO2NJS/0d2rj4y5ucjlkgcvqt6f6a4pergug5tu2b/CLTools_macOSNMOS_SDK.pkg"
  let latest ← e.sdkArchive cpio pbzx "27.0" url "20260910221111"
    ⟨.sha256, "qTDE8wu3pfk21WtgboKHYH/MiJnC8gKpDeMyrRJZaP8=", by decide⟩
  return {sdk, latest, symbolication := ← e.headerSource}

def libcxx (noCC : BuildEnv) (sources : Sources) : Plan Output :=
  let version := "22.1.6+apple-sdk-27.0"
  let install := r#"runHook preInstall
mkdir -p "$out/include" "$out/lib"
cp -v usr/lib/libc++abi.tbd usr/lib/libc++.1.tbd "$out/lib"
ln -s libc++.1.tbd "$out/lib/libc++.tbd"
cp -rv usr/include/c++ "$out/include"
runHook postInstall
"#
  noCC.legacy ("libcxx-" ++ version) [
    ("pname", "libcxx"), ("version", version), ("src", sources.latest),
    ("dontConfigure", "1"), ("dontBuild", "1"), ("installPhase", install)]

structure Context where
  env : BuildEnv
  sdk : Output
  hook : Output
  headers : Output
  jq : Output
  llvm : Output

/-- Share the hook and private headers between the minimal and full SDK. -/
def prepare (noCC : BuildEnv) (sources : Sources) (jq llvm : Output) : Plan Context := do
  let hook ← noCC.sdkHook
  let headers ← noCC.headers sources.symbolication
  return {
    env := noCC, sdk := sources.sdk, hook, headers
    jq := (jq.select? "dev").getD jq, llvm := (llvm.select? "dev").getD llvm }

def minimal (ctx : Context) : Plan Output :=
  ctx.env.buildSDK ctx.sdk ctx.hook ctx.headers ctx.jq ctx.llvm

/-- The full SDK supplies headers, libraries and the xcrun toolchain. CUPS
headers follow the compiler stage, while several Darwin libraries are inherited. -/
def full (ctx : Context) (files : Files) (apple : Apple.Results)
    (cups ncurses binutils cctools : Output) : Plan Output :=
  let libtool := (cctools.select? "libtool").getD cctools
  let xcrun := apple.xcbuild.ref "xcrun"
  let install := phase (include_str "SDK/propagate-xcrun.sh") [
    ("Info.plist", files.info), ("ToolchainInfo.plist", files.toolchain),
    ("Architectures.xcspec", files.architectures), ("PackageTypes.xcspec", files.packageTypes),
    ("ProductTypes.xcspec", files.productTypes), ("xcbuild", apple.xcbuild), ("xcrun", xcrun),
    ("libtool", libtool), ("binutils", binutils)]
  let build := phase r#"for header in '@iconv@/include/'* '@ncurses@/include/'* '@cups@/include/'*; do
  ln -s "$header" "usr/include/$(basename "$header")"
done
"# [("iconv", apple.iconv.ref "dev"), ("ncurses", ncurses.ref "dev"), ("cups", cups)]
  ctx.env.buildSDK ctx.sdk ctx.hook ctx.headers ctx.jq ctx.llvm build [
    -- libutil contributes only the library. Its headers remain in the SDK.
    ("propagatedBuildInputs", .array [.str (apple.iconv.ref "dev"), .str (apple.resolv.ref "dev"),
      .str (apple.sbuf.ref "dev"), .str apple.util]),
    ("propagatedNativeBuildInputs", .array [.str xcrun]), ("postInstall", .str install)]

end
end Nixpkgs.Darwin.SDK
