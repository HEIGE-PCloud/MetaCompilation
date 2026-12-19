module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

public def Archive.perl : Archive := ⟨"perl-5.42.3.tar.gz",
  ["mirror://cpan/src/5.0/perl-5.42.3.tar.gz"],
  ⟨.sha256, "ETd0CYWDe1zfFfDPq5Miedy0NS+RL+1vwUTotPCCNic=", by decide⟩⟩

private def Archive.xcrypt : Archive := ⟨"libxcrypt-4.5.2.tar.xz",
  ["https://github.com/besser82/libxcrypt/releases/download/v4.5.2/libxcrypt-4.5.2.tar.xz"],
  ⟨.sha256, "cVE6McAaQovM1TZ6Mv2V8RXW2sUPtbYMd51ceUKuwHE=", by decide⟩⟩

namespace Context
public section

/-- The first Perl builds libxcrypt, which then enables crypt support in the second. -/
def perl (c : Context) (src z : Ref) (crypt : Option Ref) : Define Ref :=
  let b := c.host
  let cflags := if b.clangMajor.any (· >= 21) then "-fno-strict-aliasing" else ""
  let flags := ["-de", s!"-Dprefix={outPlaceholder}", s!"-Dman1dir={outPlaceholder}/share/man/man1",
    s!"-Dman3dir={outPlaceholder}/share/man/man3", "-Dcc=cc", "-Duseshrplib", "-Uinstallusrbinperl",
    "-Dinstallstyle=lib/perl5"]
  let tail := ["-Accflags=-D_GNU_SOURCE", "-Dusethreads"] ++
    (if crypt.isNone then ["-A", "clear:d_crypt_r"] else [])
  let configure := phase (include_str "../phases/perl-pre-configure.sh")
    [("zlibDev", z.ref "dev"), ("zlib", z)]
  let install := phase (include_str "../phases/perl-post-install.sh")
    [("libSystem", b.libSystem), ("cc", b.cc), ("clang", b.clang), ("sdk", b.sdk)]
  c.build "perl" "5.42.3" src [
    ("configureFlags", .array (flags.map (fun (s : String) => TemplateAttr.str s) ++
      [.str (pkg!"-Dlocincpth={b.libSystem}/include"), .str (pkg!"-Dloclibpth={b.libSystem}/lib")] ++
      tail.map (fun (s : String) => TemplateAttr.str s))),
    ("configurePlatforms", strings []), ("configureScript", .str (pkg!"{shell b.bash} ./Configure")),
    ("dontAddPrefix", flag true), ("dontAddStaticConfigureFlags", flag true),
    ("patches", sourcePaths c.files.perlPatches), ("postConfigure", .str ""),
    ("postInstall", .str install), ("postPatch", .str (include_str "../phases/perl-post-patch.sh")),
    ("preConfigure", .str configure), ("propagatedBuildInputs", paths crypt.toList),
    ("setOutputFlags", flag false), ("setupHook", .str c.files.perlHook)]
    ["out", "man", "devdoc"] (mainProgram "perl" ++ [("NIX_CFLAGS_COMPILE", .str cflags)])
    (outChecks := [("disallowedReferences", paths [b.cc])])

def libxcrypt (c : Context) (minimalPerl : Ref) : Define Ref := do
  c.build "libxcrypt" "4.5.2" (← Archive.xcrypt.fetch c.fetchEnv) [
    ("configureFlags", strings ["--enable-hashes=strong", "--enable-obsolete-api=glibc",
      "--disable-failure-tokens", "--disable-werror"]), ("doCheck", flag true),
    ("makeFlags", strings []), ("nativeBuildInputs", paths [minimalPerl]),
    ("patches", sourcePaths [c.files.xcryptPatch]),
    ("postPatch", patchUname "build-aux/m4-autogen")] ["out", "man"]

end
end Context
end Nixpkgs.Darwin.Stage1
