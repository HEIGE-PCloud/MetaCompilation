module

public import Nixpkgs.Darwin.Stage1.Environment

open Nix
namespace Nixpkgs.Darwin.Stage1

private def Archive.zlib : Archive := ⟨"zlib-1.4.tar.gz",
  ["https://github.com/madler/zlib/releases/download/v1.4/zlib-1.4.tar.gz",
   "https://www.zlib.net/fossils/zlib-1.4.tar.gz"],
  ⟨.sha256, "At0Vl4NnenScBK290CtVuKK8x+BU9Rt2tUkZmpFq1YQ=", by decide⟩⟩

private def Archive.png : Archive := ⟨"libpng-1.6.59.tar.xz",
  ["mirror://sourceforge/libpng/libpng-1.6.59.tar.xz"],
  ⟨.sha256, "2A3So4o3+APLm2rHsUvW503cO2VHgKg4C9+TUj/bQ4k=", by decide⟩⟩

private def Archive.apng : Archive := ⟨"libpng-1.6.58-apng.patch.gz",
  ["mirror://sourceforge/libpng-apng/libpng-1.6.58-apng.patch.gz"],
  ⟨.sha256, "7ufeoi7VAoaAF5cchsY8TtHmCF3guuv9zD0zIvAPPrA=", by decide⟩⟩

private def Archive.xz : Archive := ⟨"xz-5.8.4.tar.xz",
  ["https://github.com/tukaani-project/xz/releases/download/v5.8.4/xz-5.8.4.tar.xz"],
  ⟨.sha256, "TOJAOP1CIeDRO8Gi3npNtW6QuSs791Mh9sFL5z9l3ks=", by decide⟩⟩

namespace Context
public section

def zlib (c : Context) : Plan Output := do
  let dev := "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz"
  let staticLib := "/1rk3cgkqcvdsapdc35lyidbrifq4gkcl71652d7v3hm4gps1sqsv"
  c.build "zlib" "1.4" (← Archive.zlib.fetch c.fetchEnv) [
    ("configureFlags", strings [s!"--includedir={dev}/include", s!"--sharedlibdir={outPlaceholder}/lib",
      s!"--libdir={staticLib}/lib", "--enable-shared"]),
    ("configurePlatforms", strings []), ("doCheck", flag true), ("dontAddStaticConfigureFlags", flag true),
    ("dontDisableStatic", flag true), ("dontStrip", flag false), ("installFlags", strings []),
    ("makeFlags", strings ["PREFIX=", s!"pkgconfigdir={dev}/share/pkgconfig"]),
    ("outputDoc", .str "dev"), ("patches", sourcePaths [c.files.zlibPatch]),
    ("postInstall", .str "for file in $out/lib/*.so* $out/lib/*.dylib* ; do\n  install_name_tool -id \"$file\" $file\ndone\n"),
    ("postPatch", .str (include_str "../phases/zlib-post-patch.sh")),
    ("preConfigure", .str ""), ("setOutputFlags", flag false)] ["out", "dev", "static"]

def libpng (c : Context) (z : Output) : Plan Output := do
  let png ← Archive.png.fetch c.fetchEnv
  let apng ← Archive.apng.fetch c.fetchEnv
  c.build "libpng-apng" "1.6.59" png [
    ("doCheck", flag true), ("outputBin", .str "dev"),
    ("postPatch", .str (nix!"gunzip < {apng} | patch -Np1")),
    ("propagatedBuildInputs", .array [.str (z.ref "dev")])] ["out", "dev", "man"] (parallel := false)

def xz (c : Context) : Plan Output := do
  c.build "xz" "5.8.4" (← Archive.xz.fetch c.fetchEnv) [
    ("doCheck", flag true), ("postInstall", .str "rm -rf $out/share/doc"), ("postPatch", patchUname),
    ("preCheck", .str "# Tests have a /bin/sh dependency...\npatchShebangs tests\n"),
    ("preConfigure", .str "CONFIG_SHELL=/bin/sh")] ["bin", "dev", "out", "man", "doc"]

def lzip (c : Context) : Plan Output := do
  let version := "1.26"
  let archive := Archive.tarball "mirror://savannah/lzip" "lzip" version "gz"
    ⟨.sha256, "ZBzzCWFSXL47NAzIg0NsiFTp9QMvRZ9ETeR4K2IeZXI=", by decide⟩
  c.build "lzip" version (← archive.fetch c.fetchEnv) [
    ("configureFlags", strings ["CPPFLAGS=-DNDEBUG", "CFLAGS=-O3", "CXXFLAGS=-O3", "CXX=c++"]),
    ("setupHook", .str c.files.lzipHook), ("doCheck", flag true)] ["out", "man", "info"]
    (mainProgram "lzip")

def bzip2Version := "1.0.8"

def bzip2Source (c : Context) : Plan Output :=
  let archive := Archive.tarball "https://sourceware.org/pub/bzip2" "bzip2" bzip2Version "gz"
    ⟨.sha256, "q1oDF27hBtPw+pDjgdpHjdrkBZGBU8yiSOaCzQxKImk=", by decide⟩
  archive.fetch c.fetchEnv

def bzip2 (c : Context) (src autoreconf : Output) (enableStatic := false) (enableShared := true) :
    Plan Output :=
  let version := bzip2Version
  let revision := (version.splitOn ".").getLast!
  let patch := s!"patch <<-EOF
  --- configure.ac
  +++ configure.ac
  @@ -3,3 +3,3 @@
  -AC_INIT([bzip2], [1.0.6], [Julian Seward <jseward@bzip.org>])
  +AC_INIT([bzip2], [{version}], [Julian Seward <jseward@bzip.org>])
   BZIP2_LT_CURRENT=1
  -BZIP2_LT_REVISION=6
  +BZIP2_LT_REVISION={revision}
EOF
"
  let flags := (if enableStatic then ["--enable-static"] else []) ++
    (if enableShared then [] else ["--disable-shared"])
  c.build "bzip2" version src [
    ("patchFlags", strings ["-p0"]), ("patches", sourcePaths c.files.bzip2Patches),
    ("postPatch", .str patch), ("nativeBuildInputs", inputs [autoreconf]),
    ("configureFlags", strings flags), ("dontDisableStatic", flag enableStatic),
    ("postInstall", .str "ln -s $out/lib/libbz2.so.1.0.* $out/lib/libbz2.so.1.0\n")]
    ["bin", "dev", "out", "man"]

end
end Context
end Nixpkgs.Darwin.Stage1
