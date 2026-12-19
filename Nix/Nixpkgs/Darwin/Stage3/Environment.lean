module

public import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage3
public section

/-- Packages inherited by stage 4, including the unwrapped LLVM tools. -/
structure Packages where
  sdk : Ref
  cctools : Ref
  ld64 : Ref
  xml : Ref
  openpam : Ref
  xcbuild : Ref
  binutils : Ref
  libcxx : Ref
  iconv : Ref
  resolv : Ref
  sbuf : Ref
  util : Ref
  adv : Ref
  bmake : Ref
  rt : Ref
  clang : Ref
  llvm : Ref
  tblgen : Ref
  cmake : Ref
  ninja : Ref

  bash : Ref
  ncurses : Ref
  gettext : Ref
  zlib : Ref
  libSystem : Ref

  cups : Ref
  bzip2 : Ref
  coreutils : Ref
  gmp : Ref
  grep : Ref
  pcre2 : Ref
  ffi : Ref
  openssl : Ref
  xar : Ref
  xz : Ref
  cc : Ref
  stdenv : Ref
  noCC : Ref
  file : Ref
  config : Ref
  update : Ref
  locale : Ref

def locale (fetch e : BuildEnv) (adv bmake : Ref) : Define Ref := do
  let version := "118"
  let src ← fetch.github "apple-oss-distributions" "adv_cmds" s!"adv_cmds-{version}"
    ⟨.sha256, "KzaAlqXqfJW2s31qmA0D7qteaZY57Va2o86aZrwyR74=", by decide⟩
  e.legacy s!"locale-{version}" [
    ("pname", "locale"), ("version", version), ("src", src),
    ("sourceRoot", "source/usr-share-locale.tproj"),
    ("postPatch", include_str "../phases/locale-post-patch.sh"),
    ("enableParallelBuilding", "1"), ("enableParallelChecking", "1"), ("enableParallelInstalling", "1"),
    ("nativeBuildInputs", pkg!"{adv} {bmake}"), ("installFlags", pkg!"DESTDIR={outPlaceholder}")]

end
end Nixpkgs.Darwin.Stage3
