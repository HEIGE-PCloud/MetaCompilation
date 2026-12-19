module

public import Nixpkgs.Darwin.Apple.Commands
public import Nixpkgs.Darwin.PkgConfig

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Apple
public section

/-- The minimal CMake used by the bootstrap has neither OpenSSL nor a UI.
Its own setup hooks are used when building it. -/
def cmakeMinimal (c : Context) (e : BuildEnv) (files : Files) (base : Foundation)
    (p : Inputs) (systemCmds adv : Ref) : Define Ref := do
  let version := "4.5.0"
  let tarball := Archive.tarball "https://cmake.org/files/v4.5" "cmake" version "gz"
    ⟨.sha256, "QkNS1hM+hFXgINp4cAjo3GersYggrzUyVyqzVlfkkhM=", by decide⟩
  let src ← tarball.fetch c.fetchEnv
  let darwin ← PkgConfig.replace e "darwin-binary-paths.patch" files.darwinPaths [
    ("sw_vers", pkg!"{p.darwinTools}/bin/sw_vers"), ("vm_stat", pkg!"{systemCmds}/bin/vm_stat")]
  let ps ← singleBinary e "ps" .adv_cmds (adv.ref "ps")
  let sys ← sysctl e systemCmds
  let bsd ← PkgConfig.replace e "darwin-bsd-binary-paths.patch" files.bsdPaths [
    ("ps", pkg!"{ps}/bin/ps"), ("sysctl", pkg!"{sys}/bin/sysctl")]
  let patches := TemplateAttr.array [.str files.cmakePrefix, .str files.cmakeLibc, .str darwin, .str bsd, .str files.cmakeClean]
  let hooks : List TemplateAttr := [.str files.cmakeSetup, .str files.cmakeCheck]
  let pre := phase (include_str "phases/cmake-pre-configure.sh") [("libc", c.host.libSystem)]
  let compiler := ["ar", "ranlib", "strip"].map fun (cmd : String) =>
    TemplateAttr.str (pkg!"-DCMAKE_{cmd.toUpper}:STRING={p.binutils}/bin/{cmd}")
  let flags : List TemplateAttr := [
    .str ("--docdir=share/doc/cmake-minimal-" ++ version), .str "--no-system-libs", .str "--",
    .str "-DCMAKE_CXX_COMPILER:STRING=c++", .str "-DCMAKE_C_COMPILER:STRING=cc"]
  c.build "cmake-minimal" version src [
    ("patches", patches), ("separateDebugInfo", flag true), ("setOutputFlags", flag false),
    ("setupHooks", .array hooks), ("depsBuildBuild", inputs [c.host.cc]),
    ("nativeBuildInputs", .array (hooks ++ [.str base.pkgConfig])),
    ("buildInputs", .array [.str (p.bash.ref "dev"), .str base.iconv, .str (base.iconv.ref "dev")]),
    ("preConfigure", .str pre), ("configurePlatforms", strings []),
    ("configureFlags", .array (flags ++ compiler ++ [
      .str "-DCMAKE_USE_OPENSSL:BOOL=FALSE", .str "-DBUILD_CursesDialog:BOOL=FALSE"])),
    ("preInstall", .str ""), ("dontUseCmakeConfigure", flag true)] (env := mainProgram "cmake")

def xcbuild (apple : Context) (files : Files) (p : Inputs) (ninja cmake xml : Ref) : Define Ref := do
  let version := "0.1.1-unstable-2019-11-20"
  let get := apple.fetchEnv
  let src ← get.github "facebookarchive" "xcbuild" "dbaee552d2f13640773eb1ad3c79c0d2aca7229c"
    ⟨.sha256, "7mvSuRCWU/LlIBdmnC59F4SSzJPEcQhlmEK13PNe1xc=", by decide⟩
  let googletest ← get.github "google" "googletest" "43359642a1c16ad3f4fc575c7edd0cb935810815"
    ⟨.sha256, "mKjXaawFHSRrbJBtADJ1Pdk6vtuD+ax0HFk6YaBSnXg=", by decide⟩
  let linenoise ← get.github "antirez" "linenoise" "c894b9e59f02203dbe4e2be657572cf88c4230c3"
    ⟨.sha256, "nKxwWuSqr89lvI9Y3QAW5Mo7/iFfMNj/OOQVeA/FWnE=", by decide⟩
  let pre := pkg!"rmdir ThirdParty/*\ncp -r --no-preserve=all {googletest} ThirdParty/googletest\ncp -r --no-preserve=all {linenoise} ThirdParty/linenoise\n"
  apple.build "xcbuild" version src [
    ("patches", sourcePaths files.xcbuild), ("prePatch", .str pre),
    ("postPatch", .str (include_str "phases/xcbuild-post-patch.sh")),
    ("cmakeFlags", strings ["-DCMAKE_POLICY_VERSION_MINIMUM:STRING=3.10"]),
    ("nativeBuildInputs", inputs [cmake, p.makeBinaryWrapper, ninja]),
    ("buildInputs", inputs [p.libpng, xml, p.zlib]),
    ("postInstall", .str (include_str "phases/xcbuild-post-install.sh"))]
    ["out", "xcrun"] [("NIX_CFLAGS_COMPILE", .str "-Wno-error")] (parallel := false)

def pbzx (c : Context) (files : Files) (xz xar : Ref) : Define Ref := do
  let version := "1.0.2"
  let src ← c.fetchEnv.github "NiklasRosenstein" "pbzx" s!"v{version}"
    ⟨.sha256, "ILG+K293rMUZ1S9yaEBlRDLmnVYG1jRuseFfaCs/jS8=", by decide⟩ (legacyHash := true)
  c.env.legacy s!"pbzx-{version}" [
    ("pname", "pbzx"), ("version", version), ("src", src), ("patches", files.pbzx),
    ("buildInputs", pkg!"{xz.ref "dev"} {xar.ref "dev"}"),
    ("buildPhase", "cc pbzx.c -llzma -lxar -o pbzx\n"),
    ("installPhase", "mkdir -p $out/bin\ncp pbzx $out/bin\n"), ("NIX_MAIN_PROGRAM", "pbzx")]

end
end Nixpkgs.Darwin.Apple
