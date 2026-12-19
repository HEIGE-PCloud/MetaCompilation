module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.coreutils : Archive := ⟨"coreutils-9.12.tar.xz",
  ["mirror://gnu/coreutils/coreutils-9.12.tar.xz"],
  ⟨.sha256, "pIAZhVlzPps9qZnpBUOsb4iKLKpUTY1mTFofF+Uo4hA=", by decide⟩⟩

private def Archive.findutils : Archive := ⟨"findutils-4.11.0.tar.xz",
  ["mirror://gnu/findutils/findutils-4.11.0.tar.xz"],
  ⟨.sha256, "v9GcsGzHHzNS1WfpAoTYzawCrIl3S76t8LUzsMEUMv0=", by decide⟩⟩

namespace Context
public section

def coreutils (c : Context) (gmp perl xz : Output) : Plan Output := do
  c.build "coreutils" "9.12" (← Archive.coreutils.fetch c.fetchEnv) (hardening "trivialautovarinit" ++ [
    ("buildInputs", .array [.str (gmp.ref "dev")]),
    ("configureFlags", strings ["--with-packager=https://nixos.org", "--with-selinux",
      "--enable-install-program=arch,kill,uptime", "--enable-single-binary=symlinks", "--disable-nls"]),
    ("nativeBuildInputs", .array [.str perl, .str (xz.ref "bin")]),
    ("patches", sourcePaths [c.files.coreutilsPatch]),
    ("postInstall", .str "rm -r \"$out/share\"\n"),
    ("postPatch", .str (include_str "../phases/coreutils-post-patch.sh")),
    ("preInstall", .str ""), ("separateDebugInfo", flag true)]) ["out", "info"]
    [("FORCE_UNSAFE_CONFIGURE", .str ""), ("NIX_CFLAGS_COMPILE", .str "-Wno-error=format-security"),
     ("NIX_LDFLAGS", .str "")]

def findutils (c : Context) (update coreutils : Output) : Plan Output := do
  let patch := nix!"substituteInPlace xargs/xargs.c --replace-fail 'char default_cmd[] = \"echo\";' 'char default_cmd[] = \"{coreutils}/bin/echo\";'\n"
  c.build "findutils" "4.11.0" (← Archive.findutils.fetch c.fetchEnv) [
    ("buildInputs", paths [coreutils]),
    ("configureFlags", .array [.str (nix!"SORT={coreutils}/bin/sort"), .str "--localstatedir=/var/cache"]),
    ("hardeningDisable", strings []), ("nativeBuildInputs", paths [update]),
    ("patches", sourcePaths [c.files.findutilsPatch]),
    ("postFixup", .str "moveToOutput share/man/man5 $locate\nmoveToOutput share/man/man1/locate.1.gz $locate\nmoveToOutput share/man/man1/updatedb.1.gz $locate\n"),
    ("postInstall", .str "moveToOutput bin/locate $locate\nmoveToOutput bin/updatedb $locate\n"),
    ("postPatch", .str patch)] ["out", "info", "locate"]
    (mainProgram "find" ++ [("CFLAGS", .str "-D__nonnull\\(params\\)=")])

end
end Context
end Nixpkgs.Darwin.Stage1
