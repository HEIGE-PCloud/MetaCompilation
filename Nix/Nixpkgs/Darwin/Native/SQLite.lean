module

public import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Native.SQLite
public section

structure Files where
  before : List SourceRef
  after : List SourceRef
  hook : SourceRef
  tclPatch : SourceRef

def Files.collect {m : Type → Type} [Monad m] (add : String → m SourceRef) : m Files := do
  let unzip name := add ("by-name/un/unzip/" ++ name)
  return {
    before := ← ["CVE-2014-8139.diff", "CVE-2014-8140.diff", "CVE-2014-8141.diff",
      "CVE-2014-9636.diff", "CVE-2015-7696.diff", "CVE-2015-7697.diff",
      "CVE-2014-9913.patch", "CVE-2016-9844.patch", "CVE-2018-18384.patch",
      "dont-hardcode-cc.patch"].mapM unzip
    after := ← ["06-initialize-the-symlink-flag.patch", "28-cve-2022-0529-and-cve-2022-0530.patch",
      "implicit-declarations-fix.patch", "CVE-2021-4217.patch"].mapM unzip
    hook := ← unzip "setup-hook.sh"
    tclPatch := ← add "development/interpreters/tcl/8.6-windows-disable-tzdata.patch" }

def unzip (c : Context) (files : Files) (bash bz : Ref) : Define Ref := do
  let version := "6.0"
  let name := "unzip" ++ version.replace "." "" ++ ".tar.gz"
  let src ← c.fetchEnv.fetch name ["mirror://sourceforge/infozip/" ++ name]
    ⟨.sha256, "A22WmRZG0ESe0KqVLk++IbR2zplKvCduSdMOaGcIvTc=", by decide⟩
  let debian ← c.fetchEnv.fetch "CVE-2018-1000035-unzip-buffer-overflow.patch"
    ["https://sources.debian.org/data/main/u/unzip/6.0-31/debian/patches/cve-2018-1000035-unzip-buffer-overflow.patch"]
    ⟨.sha256, "TqvD+u3dVuvD1QU0hrYfh1jYQJAnJf1VXTRyz/sJRDc=", by decide⟩
  let patch (idx : Nat) (rev : String) (hash : Hash) :=
    c.fetchEnv.fetch s!"CVE-2019-13232-{idx}.patch" [s!"https://github.com/madler/unzip/commit/{rev}.patch"]
      hash (legacyHash := true)
  let p1 ← patch 1 "41beb477c5744bc396fa1162ee0c14218ec12213"
    ⟨.sha256, "JFgv89zZJtGkbK+FBvdpmdJSXdZuNvULJdylB5lpXxI=", by decide⟩
  let p2 ← patch 2 "47b3ceae397d21bf822bc2ac73052a4b1daf8e1c"
    ⟨.sha256, "YmjpyVZfcx/b1jGtvYLucrqC3mX86yjAlJn/7SXjwkc=", by decide⟩
  let p3 ← patch 3 "6d351831be705cc26d897db44f878a978f4138fc"
    ⟨.sha256, "7p4mAYGQpRVXK2aiYRiRaEOqEAITGoa1xSdp3GY7ess=", by decide⟩
  let localPatch (p : SourceRef) := TemplateAttr.str p
  let patches := files.before.map localPatch ++ [.str debian, .str p1, .str p2, .str p3] ++ files.after.map localPatch
  -- strictflexarrays3 is absent from the Darwin defaults. Only format changes the enabled flags.
  let flags := (hardening "format").filter (·.1 != "hardeningDisable")
  c.build "unzip" version src (flags ++ [
    ("hardeningDisable", strings ["format", "strictflexarrays3"]), ("patchFlags", strings ["-p1", "-F3"]),
    ("patches", .array patches), ("postPatch", .str "sed -i '/localtime()/ d' unix/unxcfg.h\n"),
    ("nativeBuildInputs", inputs [bz]), ("buildInputs", inputs [bash, bz]),
    ("makefile", .str "unix/Makefile"), ("preConfigure", .str (include_str "../phases/unzip-pre-configure.sh")),
    ("buildFlags", strings ["generic", "D_USE_BZ2=-DUSE_BZIP2", "L_BZ2=-lbz2"]),
    ("installFlags", strings ["prefix=" ++ outPlaceholder]), ("setupHook", .str files.hook)])
    (env := mainProgram "unzip" ++ [("NIX_LDFLAGS", .str "-lbz2")]) (parallel := false)

def tcl (c : Context) (files : Files) (ac bash tzdata patchutils : Ref) : Define Ref := do
  let release := "8.6"
  let version := release ++ ".16"
  let name := s!"tcl{version}-src.tar.gz"
  let src ← c.fetchEnv.fetch name ["mirror://sourceforge/tcl/" ++ name]
    ⟨.sha256, "kcuPphdxxjwmLvtVMFm3x61nV6+lhXr2Jl5LC9wqFKU=", by decide⟩
  let patch ← c.fetchEnv.fetchPatch patchutils
    "https://github.com/tcltk/tcl/commit/1685fee268dcf1334b015840d873366a3cd8d237.patch"
    ⟨.sha256, "SWZuY4NvN9z9ka+TTICbCxPZHzhV/8JYDRPI/Vhc/8o=", by decide⟩
    (includes := ["unix/tcl.m4", "unix/configure.in"])
    (decode := "sed -e 's|configure[.]ac|configure.in|g'")
  let postPatch := phase r#"substituteInPlace library/clock.tcl \
  --replace-fail "/usr/share/zoneinfo" "@tzdata@/share/zoneinfo" \
  --replace-fail "/usr/share/lib/zoneinfo" "" \
  --replace-fail "/usr/lib/zoneinfo" "" \
  --replace-fail "/usr/local/etc/zoneinfo" ""
"# [("tzdata", tzdata)]
  let postInstall := phase r#"make install-private-headers
ln -s $out/bin/tclsh@release@ $out/bin/tclsh
if [[ -e $out/lib/libtcl@release@.a ]]; then
  ln -s $out/lib/libtcl@release@.a $out/lib/libtcl.a
fi
ln -s $out/lib/libtcl@release@.dylib $out/lib/libtcl.dylib
"# [("release", release)]
  c.build "tcl" version src [
    ("setOutputFlags", flag false), ("patches", .array [.str patch, .str files.tclPatch]),
    ("postPatch", .str postPatch), ("nativeBuildInputs", inputs [ac]), ("buildInputs", inputs [bash]),
    ("preAutoreconf", .str "cd unix\n"), ("autoreconfFlags", .str "--force --verbose"),
    ("configureFlags", strings ["tcl_cv_sys_version=Darwin-", "tcl_cv_strtod_unbroken=ok",
      "tcl_cv_strtoul_unbroken=ok", "tcl_cv_strstr_unbroken=ok", s!"--mandir={outPlaceholder}/share/man",
      "--with-tzdata=no", "--enable-threads", "--enable-man-symlinks", "--enable-64bit"]),
    ("buildFlags", strings []), ("makeFlags", strings []), ("postInstall", .str postInstall)]
    ["out", "man"] (mainProgram "tclsh")

private def compileFlags : String :=
  let enabled := ["COLUMN_METADATA", "DBSTAT_VTAB", "JSON1", "FTS3", "FTS3_PARENTHESIS",
    "FTS3_TOKENIZER", "FTS4", "FTS5", "GEOPOLY", "MATH_FUNCTIONS", "PERCENTILE",
    "PREUPDATE_HOOK", "RBU", "RTREE", "SESSION", "STMT_SCANSTATUS", "UNLOCK_NOTIFY"]
  String.intercalate " " ((enabled.map ("-DSQLITE_ENABLE_" ++ ·)) ++ [
    "-DSQLITE_SOUNDEX", "-DSQLITE_SECURE_DELETE", "-DSQLITE_MAX_VARIABLE_NUMBER=250000",
    "-DSQLITE_MAX_EXPR_DEPTH=10000"])

def sqlite (c : Context) (unzip tcl zlib : Ref) : Define Ref := do
  let version := "3.54.0"
  let digits := version.splitOn "."
  let archiveVersion := digits.headD "" ++ String.join (digits.tail.map fun v => ("0" ++ v).takeEnd 2 |>.toString) ++ "00"
  let archive (kind : String) (hash : Hash) :=
    let name := s!"sqlite-{kind}-{archiveVersion}.zip"
    c.fetchEnv.fetch name ["https://sqlite.org/2026/" ++ name] hash
  let src ← archive "src" ⟨.sha256, "iEdlmCHgxRFr0UqUZEyCupMrLZoFrIGvLjSvgUqtfFg=", by decide⟩
  let doc ← archive "doc" ⟨.sha256, "oXlaxb9JHz57W07OBBDuO04EgPaod7wnzSEnxZH+J74=", by decide⟩
  let patchName := "sqlite-3.53.3-fix-fts3corrupt4-test.patch"
  let patch ← c.fetchEnv.fetch patchName
    ["https://src.fedoraproject.org/rpms/sqlite/raw/faea37529752d0134154f3678443e2822a105834/f/" ++ patchName]
    ⟨.sha256, "cfwBOomIjm8szInOqKZfg2lmRM9K663ujKR3wVmAtrE=", by decide⟩
  let bin := "/04f3da1kmbr67m3gzxikmsl4vjz5zf777sv6m14ahv22r65aac9m"
  let dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
  let flags : List TemplateString := [pkg!"--bindir={bin}/bin", pkg!"--includedir={dev}/include",
    pkg!"--libdir={outPlaceholder}/lib", pkg!"--with-tcl={tcl}/lib", "--enable-update-limit",
    pkg!"--with-tclsh={tcl}/bin/tclsh", "--disable-readline"]
  let install := s!"mkdir -p $doc/share/doc\nunzip $docsrc\nmv sqlite-doc-{archiveVersion} $doc/share/doc/sqlite\n"
  c.build "sqlite" version src [
    ("docsrc", .str doc), ("separateDebugInfo", flag false), ("depsBuildBuild", inputs [c.host.cc]),
    ("nativeBuildInputs", inputs [unzip, tcl]), ("patches", paths [patch]),
    ("postPatch", .str (include_str "../phases/sqlite-post-patch.sh")),
    ("buildInputs", inputs [zlib]), ("preConfigure", .str "patchShebangs configure\n"),
    ("setOutputFlags", flag false), ("configureFlags", .array (flags.map TemplateAttr.str)),
    ("preBuild", .str (include_str "../phases/sqlite-pre-build.sh")), ("postInstall", .str install),
    ("checkTarget", .str ""), ("checkFlags", strings [])] ["bin", "dev", "man", "doc", "out"]
    (mainProgram "sqlite3" ++ [("TCLLIBDIR", .str (outPlaceholder ++ "/lib")),
      ("NIX_CFLAGS_COMPILE", .str compileFlags)]) (parallel := false)

def define (c : Context) (files : Files) (ac bash tzdata patchutils bzip2 zlib : Ref) :
    Define (Ref × Ref) := do
  let zip ← unzip c files bash bzip2
  let tclsh ← tcl c files ac bash tzdata patchutils
  return (zip, ← sqlite c zip tclsh zlib)

end
end Nixpkgs.Darwin.Native.SQLite
