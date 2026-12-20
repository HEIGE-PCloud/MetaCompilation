module

public import Nixpkgs.Darwin.Native.Tools

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Native.Signing

private def libplist (c : Context) (ac pkg : Ref) : Define Ref := do
  let version := "2.7.0"
  let src ← c.fetchEnv.github "libimobiledevice" "libplist" version
    ⟨.sha256, "Rc1KwJR+Pb2lN8019q5ywERrR7WA2LuLRiEvNsZSxXc=", by decide⟩
  c.env.legacy s!"libplist-{version}" [
    ("pname", "libplist"), ("version", version), ("src", src), ("NIX_MAIN_PROGRAM", "plistutil"),
    ("nativeBuildInputs", pkg!"{ac} {pkg}"), ("preAutoreconf", pkg!"export RELEASE_VERSION={version}\n"),
    ("configureFlags", "--enable-debug --without-cython"), ("postFixup", "")]
    (outputs := ["bin", "dev", "out"])

private def sigtool (c : Context) (pkg openssl plist : Ref) : Define Ref := do
  let version := "0.2.3"
  let src ← c.fetchEnv.github "nix-community" "sigtool" ("v" ++ version)
    ⟨.sha256, "bybUgdGArOPkhjIby58TGtwv1kOGgWi9MEL+Bb7SV8A=", by decide⟩
  c.env.legacy s!"sigtool-{version}" [
    ("pname", "sigtool"), ("version", version), ("src", src), ("NIX_MAIN_PROGRAM", "sigtool"),
    ("nativeBuildInputs", pkg), ("buildInputs", pkg!"{openssl.ref "dev"} {plist.ref "dev"}"),
    ("installFlags", "PREFIX=$(out)")]

private def oniguruma (c : Context) (ac : Ref) : Define Ref := do
  let version := "6.9.10"
  let name := s!"onig-{version}.tar.gz"
  let src ← c.fetchEnv.fetch name [s!"https://github.com/kkos/oniguruma/releases/download/v{version}/{name}"]
    ⟨.sha256, "Klz8WuJZ5Ol/hraN//wVLNr/6U4gYLdwy4JyONdp/AU=", by decide⟩
  c.build "oniguruma" version src [
    ("nativeBuildInputs", inputs [ac]), ("configureFlags", strings ["--enable-posix-api=yes"]),
    ("outputBin", .str "dev")] ["dev", "lib", "out"] (mainProgram "onig-config") (parallel := false)

private def jq (c : Context) (remove ac bison tzdata regex : Ref) : Define Ref := do
  let version := "1.8.2"
  let name := s!"jq-{version}.tar.gz"
  let src ← c.fetchEnv.fetch name [s!"https://github.com/jqlang/jq/releases/download/jq-{version}/{name}"]
    ⟨.sha256, "cbjW6PX+gfbG0NEQ44kiUfbOdu0JWr0xXibm4Rk6868=", by decide⟩
  let configure := pkg!"echo \"#!/bin/sh\" > scripts/version\necho \"echo {version}\" >> scripts/version\npatchShebangs scripts/version\n"
  let fixup := r#"remove-references-to \
  -t "$dev" \
  -t "$man" \
  -t "$doc" \
  "$bin/bin/jq"
"#
  let check := r#"$bin/bin/jq -r '.values[1]' <<< '{"values":["hello","world"]}' | grep '^world$' > /dev/null
"#
  c.build "jq" version src [
    ("buildInputs", inputs [regex]), ("nativeBuildInputs", inputs [remove, ac, bison]),
    ("postPatch", .str ""), ("preConfigure", .str configure), ("preBuild", .str "rm -r ./vendor/oniguruma\n"),
    ("configureFlags", strings ["--bindir=${bin}/bin", "--sbindir=${bin}/bin",
      "--datadir=${doc}/share", "--mandir=${man}/share/man"]),
    ("postFixup", .str fixup), ("doInstallCheck", flag true), ("installCheckTarget", .str "check"),
    ("preInstallCheck", .str (pkg!"substituteInPlace tests/shtest \\\n  --replace-fail \"TZ=\" \"TZ={tzdata}/share/zoneinfo/\"\n")),
    ("postInstallCheck", .str check)] ["bin", "doc", "man", "dev", "out"] (mainProgram "jq")

/-- Stage 1 overrides sigtool in the stage-0 signing utilities. Both programs
that edit binaries need the same script to restore Mach-O signatures. -/
public def define (dir : TemplateString) (c : Context) (noCC : BuildEnv) (files : Native.Files)
    (ac bison pkg openssl perl tzdata : Ref) : Define (Ref × Ref) := do
  let tool ← sigtool c pkg openssl (← libplist c ac pkg)
  let stage0 : BuildEnv := ⟨c.src, c.boot.tools, c.boot.noCC⟩
  let signing ← stage0.legacy "signing-utils" [
    ("dontUnpack", "1"), ("dontConfigure", "1"), ("dontBuild", "1"),
    ("installPhase", pkg!"substituteAll {files.signing} $out\n"), ("sigtool", tool),
    ("codesignAllocate", pkg!"{stage0.tools}/bin/codesign_allocate")]
  let vars : Env := [("shell", shell noCC.tools), ("signingUtils", signing), ("storeDir", dir)]
  let nuke ← PkgConfig.replace noCC "nuke-refs" files.nuke (("perl", (perl : TemplateString)) :: vars)
    (executable := true)
  let remove ← PkgConfig.replace noCC "remove-references-to" files.remove vars (executable := true)
  return (nuke, ← jq c remove ac bison tzdata (← oniguruma c ac))

end Nixpkgs.Darwin.Native.Signing
