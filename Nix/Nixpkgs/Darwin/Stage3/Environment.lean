module

public import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage3
public section

/-- Packages inherited by stage 4, including the unwrapped LLVM tools. -/
structure Packages where
  sdk : Output
  cctools : Output
  ld64 : Output
  xml : Output
  openpam : Output
  xcbuild : Output
  binutils : Output
  libcxx : Output
  iconv : Output
  resolv : Output
  sbuf : Output
  util : Output
  adv : Output
  bmake : Output
  rt : Output
  clang : Output
  llvm : Output
  tblgen : Output
  cmake : Output
  ninja : Output

  bash : Output
  ncurses : Output
  gettext : Output
  zlib : Output
  libSystem : Output

  cups : Output
  bzip2 : Output
  coreutils : Output
  gmp : Output
  grep : Output
  pcre2 : Output
  ffi : Output
  openssl : Output
  xar : Output
  xz : Output
  cc : Output
  stdenv : Output
  noCC : Output
  file : Output
  config : Output
  update : Output
  locale : Output

def locale (fetch e : BuildEnv) (adv bmake : Output) : Plan Output := do
  let version := "118"
  let src ← fetch.github "apple-oss-distributions" "adv_cmds" s!"adv_cmds-{version}"
    ⟨.sha256, "KzaAlqXqfJW2s31qmA0D7qteaZY57Va2o86aZrwyR74=", by decide⟩
  e.legacy s!"locale-{version}" [
    ("pname", "locale"), ("version", version), ("src", src),
    ("sourceRoot", "source/usr-share-locale.tproj"),
    ("postPatch", include_str "../phases/locale-post-patch.sh"),
    ("enableParallelBuilding", "1"), ("enableParallelChecking", "1"), ("enableParallelInstalling", "1"),
    ("nativeBuildInputs", nix!"{adv} {bmake}"), ("installFlags", nix!"DESTDIR={outPlaceholder}")]

end
end Nixpkgs.Darwin.Stage3
