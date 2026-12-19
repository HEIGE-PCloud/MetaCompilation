module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.openssl : Archive := ⟨"openssl-3.5.9.tar.gz",
  ["https://github.com/openssl/openssl/releases/download/openssl-3.5.9/openssl-3.5.9.tar.gz"],
  ⟨.sha256, "YD9WAuLu8A13+9Qp003NWCK7MBdXobyc2yTGcPHrhZo=", by decide⟩⟩

namespace Context
public section

def openssl (c : Context) (wrapper perl coreutils : Output) : Plan Output := do
  let patch := nix!"patchShebangs Configure\nsubstituteInPlace config --replace '/usr/bin/env' '{coreutils}/bin/env'\n"
  let fixup := phase (include_str "../phases/openssl-post-fixup.sh") [("perl", perl)]
  c.build "openssl" "3.5.9" (← Archive.openssl.fetch c.fetchEnv) [
    ("__darwinAllowLocalNetworking", flag true), ("checkFlags", strings ["VERBOSE_FAILURE_PROGRESS=1"]),
    ("checkTarget", .str "test"),
    ("configureFlags", strings ["shared", "--libdir=lib", "--openssldir=etc/ssl", "no-afalgeng"]),
    ("configurePlatforms", strings []), ("configureScript", .str "./Configure darwin64-arm64-cc"),
    ("doCheck", flag true), ("dontAddStaticConfigureFlags", flag true),
    ("makeFlags", strings ["MANDIR=$(man)/share/man", "MANSUFFIX=ssl"]),
    ("nativeBuildInputs", paths [wrapper, perl]), ("patches", sourcePaths c.files.opensslPatches),
    ("postFixup", .str fixup), ("postInstall", .str (include_str "../phases/openssl-post-install.sh")),
    ("postPatch", .str patch),
    ("preCheck", .str "patchShebangs util\nexport HARNESS_JOBS=${enableParallelChecking:+$NIX_BUILD_CORES}\n"),
    ("separateDebugInfo", flag false), ("setOutputFlags", flag false)]
    ["bin", "dev", "out", "man", "doc"] (mainProgram "openssl")

end
end Context
end Nixpkgs.Darwin.Stage1
