module

public import Nixpkgs.Darwin.Stage1

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Stage3
public section

/-- Packages inherited by stage 4, including the unwrapped LLVM tools. -/
structure Base (α : Type) where
  sdk : α
  cctools : α
  ld64 : α
  xml : α
  openpam : α
  xcbuild : α
  binutils : α
  libcxx : α
  iconv : α
  resolv : α
  sbuf : α
  util : α
  adv : α
  bmake : α
  rt : α
  clang : α
  llvm : α
  tblgen : α
  cmake : α
  ninja : α

structure Inherited (α : Type) extends Base α where
  bash : α
  ncurses : α
  gettext : α
  zlib : α
  libSystem : α

/-- The preceding stage supplies a separate SDK without propagated inputs
for Apple packages that the regular SDK itself depends on. -/
structure Inputs (α : Type) extends Inherited α where
  oldCc : α
  oldSdk : α
  oldMinimalSDK : α
  oldFile : α
  oldConfig : α
  oldUpdate : α
  oldLocale : α

/-- Stage 3 rebuilds the tools used to construct the final environment. -/
structure Packages extends Inherited Output where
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

def environment (src : Sources) (seed : Output) (p : Inputs Output) (sdk : Option Output) :=
  let previous : Transition := ⟨p.bash, p.oldFile, p.oldLocale, p.oldUpdate, p.oldConfig⟩
  previous.make src seed "stage3" (sdk.map (p.oldCc, ·)) false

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
