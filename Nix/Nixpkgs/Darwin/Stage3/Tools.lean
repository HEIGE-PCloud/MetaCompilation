module

public import Nixpkgs.Darwin.Stage3.Environment

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage3
public section

structure Files where
  grep : StorePath
  xar : List StorePath

def Files.collect {m : Type → Type} [Monad m] (add : String → m StorePath) : m Files := do
  let patches := [
    "0001-Update-tests-for-Python-3-and-Nix-sandbox.patch",
    "0002-Update-for-modern-liblzma5-versions.patch",
    "0003-Fix-undefined-EXT2_ECOMPR_FL-for-e2fsprogs.patch",
    "0004-Fix-compatibility-with-openssl-1.0.patch",
    "0005-Fix-configure.ac-for-Linux-headers.patch",
    "0006-Fix-more-non-Darwin-stuff.patch",
    "0007-replace-initialized-constant-with-define-statement.patch",
    "0008-Fix-configure.ac-not-finding-AR-with-target-prefix.patch",
    "0009-Add-useless-descriptions-to-AC_DEFINE.patch",
    "0010-Update-configure.ac-for-openssl-libxml2-liblzma-and-.patch",
    "0011-Fix-missing-includes-and-silence-string-format-warni.patch",
    "0012-Fix-char-signedness-for-ARM-and-PowerPC.patch",
    "0013-Enable-extended-attributes-for-btrfs.patch",
    "0014-Fix-segfault-when-copying-xattr-buffers.patch",
    "0015-Fix-segfault-in-xar_attrcopy_from_heap.patch",
    "0016-Do-not-set-property-for-empty-ACL.patch",
    "0017-Fix-time-format-for-musl.patch",
    "0018-Replace-memcpy-with-memmove-for-musl.patch",
    "0019-Prefer-OpenSSL-over-CommonCrypto-if-available.patch",
    "0020-Fall-back-to-readlink-on-Linux.patch"]
  return {
    grep := ← add "by-name/gn/gnugrep/gnulib-float-h-tests-port-to-C23-PowerPC-GCC.patch"
    xar := ← patches.mapM fun file => add ("by-name/xa/xar/patches/" ++ file) }

def grep (c : Context) (files : Files) (update pcre iconv bash : Output) (perl : Option Output) : Plan Output := do
  let version := "3.12"
  let archive := Archive.gnu "grep" version "xz"
    ⟨.sha256, "JkmyfA6Q5jLq3NdXvgbG6aT0jZQd5R58D4P/dkCKB7k=", by decide⟩
  let install := r##"rm $out/bin/egrep $out/bin/fgrep
echo "#! /bin/sh" > $out/bin/egrep
echo "exec $out/bin/grep -E \"\$@\"" >> $out/bin/egrep
echo "#! /bin/sh" > $out/bin/fgrep
echo "exec $out/bin/grep -F \"\$@\"" >> $out/bin/fgrep
chmod +x $out/bin/egrep $out/bin/fgrep
"##
  c.build "gnugrep" version (← archive.fetch c.fetchEnv) [
    ("patches", sourcePaths [files.grep]),
    ("postPatch", .str "substituteInPlace Makefile.in --replace-fail \"gnulib-tests\" \"\"\n"),
    -- glibcLocales is null on Darwin. Structured lists preserve that entry.
    ("nativeBuildInputs", .array (.str update :: (perl.toList.flatMap fun (o : Output) => [.str o, .literal .null]))),
    ("buildInputs", inputs [pcre, iconv, bash]),
    ("doCheck", flag perl.isSome), ("preConfigure", .str "export MKDIR_P=\"mkdir -p\"\n"),
    ("postInstall", .str install)] ["out", "info"] (mainProgram "grep")

def cupsHeaders (c : Context) (resolv : Output) : Plan Output := do
  let version := "2.4.20"
  let name := s!"cups-{version}-source.tar.gz"
  let url := s!"https://github.com/OpenPrinting/cups/releases/download/v{version}/{name}"
  let src ← c.fetchEnv.fetch name [url] ⟨.sha256, "q02c1/PlgGAJHSsklyIj1kAWdfEcSbZav09u8x3qIv8=", by decide⟩
  c.build "cups-headers" version src [
    ("dontBuild", flag true), ("buildInputs", inputs [resolv]),
    ("configureFlags", strings ["ac_cv_path_AR=ar"]), ("installTargets", strings ["install-headers"])]
    (parallel := false)

def xar (c : Context) (files : Files) (hook ssl z xml bz xz : Output) : Plan Output := do
  let version := "503"
  let src ← c.fetchEnv.github "apple-oss-distributions" "xar" s!"xar-{version}"
    ⟨.sha256, "QdK7NTN3A/EWr+vdfT5ZLTdX+wOmfnqvL5yJeiiPwtM=", by decide⟩
  let headers := [ssl, z, xml, bz, xz].map fun o => o.ref "dev"
  -- xarMinimal overrides e2fsprogs with null, an empty word in a legacy list.
  c.env.legacy s!"xar-minimal-{version}" [
    ("pname", "xar-minimal"), ("version", version), ("src", src),
    ("patches", join " " (files.xar.map fun (f : StorePath) => (f : BuildString))),
    ("patchFlags", "-p2"), ("sourceRoot", "source/xar"), ("NIX_MAIN_PROGRAM", "xar"),
    ("nativeBuildInputs", hook), ("buildInputs", join " " (headers ++ [("" : BuildString)])),
    ("NIX_CFLAGS_COMPILE", nix!"-isystem {xml.ref "dev"}/include/libxml2")]
    ["lib", "dev"] (strict := true)

end
end Nixpkgs.Darwin.Stage3
