module

public import Nixpkgs.Darwin.Apple.Environment

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Apple
public section

def libxo (c : Context) (p : Inputs) : Plan Output := do
  let version := "1.7.5"
  let src ← c.fetchEnv.github "Juniper" "libxo" version
    ⟨.sha256, "ElSxegY2ejw7IuIMznfVpl29Wyvpx9k1BdXregzYsoQ=", by decide⟩
  let patch := phase (include_str "phases/libxo-post-patch.sh") [("libtool", p.libtool)]
  c.build "libxo" version src [
    ("postPatch", .str patch),
    ("configureFlags", strings ["ac_cv_func_malloc_0_nonnull=yes", "ac_cv_func_realloc_0_nonnull=yes"]),
    ("nativeBuildInputs", inputs [p.autoreconfHook]), ("buildInputs", inputs [p.autoreconfHook, p.bash, p.perl]),
    ("postInstall", .str "moveToOutput \"bin/libxo-config\" \"$dev\"\npatchShebangs --host \"$out/bin\"\n")]
    ["bin", "out", "dev", "man"] (parallel := false)

def openpam (c : Context) (hook pkgConfig : Output) : Plan Output := do
  let version := "20230627"
  let archive := Archive.tarball "mirror://sourceforge/openpam/openpam/Ximenia" "openpam" version "gz"
    ⟨.sha256, "DZrI9bVaYkH1Bz8T7/HpVGFCLEWsGjBEXX4QaOkdtP0=", by decide⟩
  c.build "openpam" version (← archive.fetch c.fetchEnv)
    [("nativeBuildInputs", inputs [hook, pkgConfig])] (parallel := false)

/-- The GitLab archive URL has no extension hint, so fetchzip uses its last
path component and includes the unzip helper and a null locale on Darwin. -/
private def xmlArchive (e : BuildEnv) (version : String) (unzip : Output) : Plan Output :=
  let file := s!"archive.tar.gz?sha=refs%2Ftags%2Fv{version}"
  let url := "https://gitlab.gnome.org/api/v4/projects/GNOME%2Flibxml2/repository/" ++ file
  let post := (include_str "../phases/fetch-headers.sh").replace "download.tar.gz" file
  e.fetch "source" [url] ⟨.sha256, "NHk5HIGBRmWwRbX2JMBmMDiIDdee2atZEfhz3QTgcOo=", by decide⟩
    (recursive := true) (postFetch := post) (downloadToTemp := true)
    (extra := [("stripRoot", flag true), ("nativeBuildInputs", .array [.str e.tools, .str unzip, .literal .null])])

def libxml2 (apple : Context) (e : BuildEnv) (files : Files)
    (base : Foundation) (p : Inputs) : Plan Output := do
  let version := "2.15.4"
  let src ← xmlArchive apple.fetchEnv version p.unzip
  let hook ← e.setupHook "find-xml-catalogs-hook" files.xmlHook
  let dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
  let flags := ["--exec-prefix=" ++ dev, "--disable-static", "--enable-shared", "--without-icu",
    "--without-python", "", "--without-http", "--without-zlib", "--without-docs"]
  let fixup := "# xml2-config will end up in $dev, so we must patch its shebangs for the build host\npatchShebangs --build $bin/bin/xml2-config\n"
  apple.build "libxml2" version src [
    ("outputMan", .str "bin"), ("nativeBuildInputs", inputs [base.pkgConfig, p.autoreconfHook]),
    ("propagatedBuildInputs", inputs [hook, base.iconv]), ("configureFlags", strings flags),
    ("installFlags", strings []), ("doCheck", flag true),
    ("preCheck", .str "export DYLD_LIBRARY_PATH=\"$PWD/.libs:$DYLD_LIBRARY_PATH\"\n"),
    ("preConfigure", .str "MACOSX_DEPLOYMENT_TARGET=10.16\n"), ("preInstall", .str ""),
    ("preFixup", .str fixup), ("postFixup", .str "moveToOutput bin/xml2-config \"$dev\"\n")]
    ["bin", "dev", "out"]

/-- Apple's libsbuf has no source release, so build the ABI-compatible FreeBSD variant. -/
def libsbuf (apple : Context) (files : Files) (tools : Tools) : Plan Output := do
  let version := "14.1.0"
  let get (name path : String) (hash : Hash) :=
    apple.fetchEnv.fetch name [s!"https://cgit.freebsd.org/src/plain/{path}?h=release/{version}"] hash
  let sbuf ← get "subr_sbuf.c" "sys/kern/subr_sbuf.c"
    ⟨.sha256, "+wIcXz2wuYzOXmbxjDYBh7lIpoVtw+SW/l7oMXFJUcc=", by decide⟩
  let prf ← get "subr_prf.c" "sys/kern/subr_prf.c"
    ⟨.sha256, "Sd+kJ7/RwwndK1N6YvqQqPTQRA0ajPAT0yk0rOPRpW8=", by decide⟩
  let header ← get "usbuf.h" "sys/sys/sbuf.h"
    ⟨.sha256, "CCwh9kI/X1u16hHWiiBipvBzDKvo2S2OFtI4Jo6HF0E=", by decide⟩
  let man ← get "sbuf.9" "share/man/man9/sbuf.9"
    ⟨.sha256, "43uUIGvYX0NvikcGTTJHrokHvubQ89ztLv/BK3MP0YY=", by decide⟩
  apple.env.structured s!"libsbuf-{version}" (package "libsbuf" version ++ [
    ("srcs", paths [sbuf, prf, header, man]), ("sourceRoot", .str "source"),
    ("unpackPhase", .str (include_str "phases/libsbuf-unpack.sh")), ("patches", sourcePaths [files.sbufPatch]),
    ("postPatch", .str (nix!"substitute '{files.sbuf}' \"meson.build\" --subst-var version\n")),
    ("nativeBuildInputs", inputs [tools.meson, tools.ninja])]) (outputs := ["out", "dev", "man"])

def libutil (apple : Context) (e : BuildEnv) (files : Files) (tools : Tools) (xnu : Output) :
    Plan Output := do
  let headers ← privateHeaders e .copyfile (include_str "phases/copyfile-headers.sh") [("xnu", xnu)]
  let copyfile ← mkAppleDerivation apple tools .copyfile files.copyfile
    "sha256-SYW6pBlCQkcbkBqCq+W/mDYZZ7/co2HlPZwXzgh/LnI="
    (env := [("NIX_CFLAGS_COMPILE", .str (nix!"-I{headers}/include"))])
  mkAppleDerivation apple tools .libutil files.libutil
    "sha256-LwR9fmvcdJ/QYlOx+7ffhV4mKvjkwN3rX3+yHSCovKQ=" (build := [copyfile])

def libresolv (apple : Context) (e : BuildEnv) (files : Files) (tools : Tools) (libc : Output) :
    Plan Output := do
  let headers ← privateHeaders e .libresolv (include_str "phases/libresolv-headers.sh")
    [("dyld", ← Release.dyld.fetch apple.fetchEnv)]
  let configd ← Release.configd.fetch apple.fetchEnv
  let info ← Release.Libinfo.fetch apple.fetchEnv
  let notify ← Release.Libnotify.fetch apple.fetchEnv
  let flags := nix!"-I{headers}/include -I{configd}/dnsinfo -I{info}/lookup.subproj -I{notify}"
  let patch := phase (include_str "phases/libresolv-post-patch.sh") [("Libc", libc)]
  mkAppleDerivation apple tools .libresolv files.libresolv
    "sha256-pQ1eFMPnSy8M3pfvv+sPyale9xDlVCMif0EWO8PO7zg=" [
      ("postPatch", .str patch), ("postInstall", .str "ln -s ../nameser.h \"${!outputDev}/include/arpa\"\n")]
    (env := [("NIX_CFLAGS_COMPILE", .str flags)])

end
end Nixpkgs.Darwin.Apple
