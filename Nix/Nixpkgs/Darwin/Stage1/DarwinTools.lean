module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1.Context
public section

def unifdef (c : Context) : Plan Output := do
  let version := "2.12"
  let archive := Archive.tarball "https://dotat.at/prog/unifdef" "unifdef" version "xz"
    ⟨.sha256, "Q84PAuzc3HI7JHVXVWPdsZLpiMiG02gmC8CmOu46xAA=", by decide⟩
  c.env.legacy s!"unifdef-{version}" [
    ("pname", "unifdef"), ("version", version), ("src", ← archive.fetch c.fetchEnv),
    ("patches", c.files.unifdefPatch), ("makeFlags", "prefix=$(out) DESTDIR=")]

def ed (c : Context) (lzip bash : Output) : Plan Output := do
  let version := "1.22.6"
  let archive := Archive.gnu "ed" version "lz"
    ⟨.sha256, "PzOyITUhnDnDxpX3txccJWfT4qF8eYwKkGBzIMuyaPI=", by decide⟩
  c.build "ed" version (← archive.fetch c.fetchEnv) [
    ("nativeBuildInputs", inputs [lzip]), ("buildInputs", inputs [bash]),
    ("configureFlags", strings ["CC=cc"]), ("doCheck", flag true)]
    (env := mainProgram "ed") (parallel := false)

def pcre2 (c : Context) (update : Output) : Plan Output := do
  let version := "10.49"
  let base := s!"https://github.com/PCRE2Project/pcre2/releases/download/pcre2-{version}"
  let archive := Archive.tarball base "pcre2" version "bz2"
    ⟨.sha256, "U8FW4bpBaiDajmU5XaoTLaDYDnaRBCTKyj/Nrngx04Q=", by decide⟩
  c.build "pcre2" version (← archive.fetch c.fetchEnv) [
    ("nativeBuildInputs", inputs [update]),
    ("configureFlags", strings ["--enable-pcre2-16", "--enable-pcre2-32", "--enable-jit=auto"]),
    ("postFixup", .str "moveToOutput bin/pcre2-config \"$dev\"\n")]
    ["bin", "dev", "out", "doc", "man", "devdoc"]

def tzdata (c : Context) (bash : Output) : Plan Output := do
  let version := "2026f"
  let release (kind : String) (hash : Hash) :=
    let file := s!"tz{kind}{version}.tar.gz"
    c.fetchEnv.fetch file [s!"https://data.iana.org/time-zones/releases/{file}"] hash
  let data ← release "data" ⟨.sha256, "AbSpHOxRZ+1IwR6Kt48gSM6teM6UsMr8rQroxaMETT0=", by decide⟩
  let code ← release "code" ⟨.sha256, "WhjaATk2ee8lWSFNxodWP389BWkfb1i3+8AWbz55bNY=", by decide⟩
  -- Nix output placeholders are "/" followed by nix32(sha256("nix-output:" ++ name)).
  let bin := "/04f3da1kmbr67m3gzxikmsl4vjz5zf777sv6m14ahv22r65aac9m"
  let man := "/13w3w5jxr32cwlhkkhgz7w65fffzgv7fkd48zi7ncz9ghqzhnqpw"
  let dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
  let flags := [s!"TOPDIR={outPlaceholder}", s!"TZDIR={outPlaceholder}/share/zoneinfo",
    s!"BINDIR={bin}/bin", s!"ZICDIR={bin}/bin", "ETCDIR=$(TMPDIR)/etc",
    "TZDEFAULT=tzdefault-to-remove", s!"LIBDIR={dev}/lib", s!"MANDIR={man}/share/man",
    "AWK=awk", "CURL=:", "CFLAGS=-DHAVE_LINK=0", "CFLAGS+=-DZIC_BLOAT_DEFAULT=\\\"fat\\\"",
    "cc=cc", "AR=ar", "REDO=posix_right"]
  c.env.structured s!"tzdata-{version}" (package "tzdata" version ++ [
    ("srcs", paths [data, code]), ("sourceRoot", .str "."), ("propagatedBuildOutputs", strings []),
    ("buildInputs", inputs [bash]), ("makeFlags", strings flags), ("doCheck", flag true),
    ("checkTarget", .str "check"), ("installFlags", strings []),
    ("postInstall", .str (include_str "../phases/tzdata-post-install.sh")),
    ("preCheck", .str (include_str "../phases/tzdata-pre-check.sh")),
    ("setupHook", .str c.files.tzdataHook)]) (parallel := true) (outputs := ["out", "bin", "man", "dev"])

/-- Darwin uses Apple's source release. Stage 1 disables checks to avoid pulling in DejaGNU. -/
def libffi (c : Context) (autoreconf texinfo : Output) : Plan Output := do
  let version := "40"
  let src ← c.fetchEnv.github "apple-oss-distributions" "libffi" s!"libffi-{version}"
    ⟨.sha256, "xHefZVsZg9kUXV0t/HLdjPkkD/hn/4bvdRVJ4PsQLeM=", by decide⟩
  let configure := configureBuildHost ["--with-gcc-arch=generic", "--enable-builddir=build"]
  c.build "libffi" version src (configure ++ [
    ("releaseName", .str "libffi"), ("patches", sourcePaths c.files.ffiPatches),
    ("postPatch", .str "substituteInPlace src/closures.c --replace-fail /usr/lib \"$out/lib\"\n"),
    ("nativeBuildInputs", inputs [autoreconf, texinfo]),
    ("postConfigure", .str (include_str "../phases/libffi-post-configure.sh")),
    ("postBuild", .str (include_str "../phases/libffi-post-build.sh")),
    ("postInstall", .str "ln -s \"$dev/include\" \"$dev/include/ffi\"\ncp libffi-trampolines.dylib \"$out/lib/libffi-trampolines.dylib\"\n"),
    ("preCheck", .str (include_str "../phases/libffi-pre-check.sh")),
    ("dontStrip", flag false), ("doCheck", flag false)]) ["out", "dev", "man", "info"]

end
end Nixpkgs.Darwin.Stage1.Context
