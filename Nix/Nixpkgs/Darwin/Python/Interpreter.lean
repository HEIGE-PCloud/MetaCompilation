module

public import Nixpkgs.Darwin.PkgConfig

open Nix Nixpkgs.Darwin.Stage1
namespace Nixpkgs.Darwin.Python
public section

structure Inputs where
  bash : Ref
  bzip2 : Ref
  ffi : Ref
  ncurses : Ref
  xz : Ref
  openssl : Ref
  sqlite : Ref
  zlib : Ref
  tzdata : Ref
  readline : Ref
  nukeRefs : Ref
  pkgConfig : Ref
  findutils : Ref
  makeWrapper : Ref
  makeBinaryWrapper : Ref
  perl : Ref
  coreutils : Ref
  installShellFiles : Ref

structure Files where
  setup : SourceRef
  cpythonPatches : List SourceRef
  builder : SourceRef
  cross : SourceRef
  setuptoolsPatch : SourceRef
  outputDist : SourceRef
  removeBytecode : SourceRef
  removeTests : SourceRef
  namespaces : SourceRef
  wrap : SourceRef
  catchConflicts : SourceRef
  conflictScript : SourceRef
  checkImports : SourceRef
  pypaInstall : SourceRef
  pypaBuild : SourceRef
  checkRuntime : SourceRef
  runtimeScript : SourceRef
  checkMetadata : SourceRef
  compareScript : SourceRef
  retrieveScript : SourceRef
  relax : SourceRef
  ninjaHook : SourceRef
  ninjaPatch : SourceRef
  mesonHook : SourceRef
  cmakePatch : SourceRef
  rpathPatch : SourceRef
  mesonPatches : List SourceRef

def Files.collect {m : Type → Type} [Monad m] (add : String → m SourceRef) : m Files := do
  let py file := add ("development/interpreters/python/" ++ file)
  let hook name := py ("hooks/" ++ name ++ ".sh")
  let meson file := add ("by-name/me/meson/" ++ file)
  let patches ← ["3.14/no-ldconfig.patch", "3.13/virtualenv-permissions.patch"].mapM
    fun f => py ("cpython/" ++ f)
  return {
    setup := ← py "setup-hook.sh", cpythonPatches := patches
    builder := ← add "build-support/buildenv/builder.pl"
    cross := ← add "development/python-modules/installer/cross.patch"
    setuptoolsPatch := ← add "development/python-modules/setuptools/reproducible-wheel.patch"
    outputDist := ← hook "python-output-dist-hook"
    removeBytecode := ← hook "python-remove-bin-bytecode-hook"
    removeTests := ← hook "python-remove-tests-dir-hook"
    namespaces := ← hook "python-namespaces-hook"
    wrap := ← py "wrap.sh"
    catchConflicts := ← hook "python-catch-conflicts-hook"
    conflictScript := ← py "catch_conflicts/catch_conflicts.py"
    checkImports := ← hook "python-imports-check-hook"
    pypaInstall := ← hook "pypa-install-hook"
    pypaBuild := ← hook "pypa-build-hook"
    checkRuntime := ← hook "python-runtime-deps-check-hook"
    runtimeScript := ← py "hooks/python-runtime-deps-check-hook.py"
    checkMetadata := ← hook "python-metadata-check-hook"
    compareScript := ← py "hooks/python-metadata-check-hook-compare.py"
    retrieveScript := ← py "hooks/python-metadata-check-hook-retrieve.py"
    relax := ← hook "python-relax-deps-hook"
    ninjaHook := ← add "by-name/ni/ninja/setup-hook.sh"
    ninjaPatch := ← add "by-name/ni/ninja/0001-spawn-sh-instead-of-bin-sh.patch"
    mesonHook := ← meson "setup-hook.sh"
    cmakePatch := ← meson "000-nixpkgs-cmake-prefix-path.patch"
    rpathPatch := ← meson "001-fix-rpath.patch"
    mesonPatches := ← ["002-clear-old-rpath.patch", "003-more-env-vars.patch",
      "004-gir-fallback-path.patch", "005-boost-Do-not-add-system-paths-on-nix.patch",
      "007-freebsd-pkgconfig-path.patch"].mapM meson }

def minor := "3.14"
def version := minor ++ ".10"
def executable := "python" ++ minor
def site := "lib/" ++ executable ++ "/site-packages"
def interpreter (python : Ref) := pkg!"{python}/bin/{executable}"

def runCommand (e : BuildEnv) (name : String) (command : TemplateString) : Define Ref :=
  e.structured name [("buildCommand", .str command), ("passAsFile", strings ["buildCommand"])]
    (parallel := true)

/-- The stage-1 CPython override omits Expat, GDBM, zstd, mpdecimal, mime
types and sitecustomize to keep the interpreter below Meson in the graph. -/
def cpython (dir : TemplateString) (c : Context) (noCC : BuildEnv) (files : Files) (p : Inputs) : Define Ref := do
  let name := s!"Python-{version}.tar.xz"
  let src ← c.fetchEnv.fetch name [s!"https://www.python.org/ftp/python/{version}/{name}"]
    ⟨.sha256, "3kFKVxGavvUnhNiZPjQdU67WNfwrBcJgfZ+YosW3IDI=", by decide⟩
  let hook ← PkgConfig.replace noCC "setup-hook.sh" files.setup [("sitePackages", site)]
  let setup ← runCommand noCC "python-setup-hook.sh" (pkg!"cp {hook} $out\n")
  let libs := [p.bzip2, p.ffi, p.ncurses, p.xz, p.openssl, p.sqlite, p.zlib, p.tzdata, p.readline]
  let env : Attrs := [
    ("CPPFLAGS", .str (join " " (libs.map fun (o : Ref) => pkg!"-I{o.ref "dev"}/include"))),
    ("LDFLAGS", .str (join " " (libs.map fun (o : Ref) => pkg!"-L{o}/lib"))),
    ("LIBS", .str ""), ("NIX_LDFLAGS", .str ""), ("PYTHONHASHSEED", .literal (.num 0))]
  let flags : List TemplateString := ["--without-ensurepip", pkg!"--with-openssl={p.openssl.ref "dev"}",
    pkg!"--with-tzpath={p.tzdata}/share/zoneinfo", "--enable-shared", "--enable-gil",
    "--enable-loadable-sqlite-extensions"]
  let install := phase (include_str "post-install.sh") [
    ("libPrefix", executable), ("sitePackages", site), ("storeDir", dir),
    ("keep-references", pkg!"-e {outPlaceholder} -e {p.tzdata}")]
  c.build "python3" version src [
    ("nativeBuildInputs", inputs [p.nukeRefs, p.pkgConfig]), ("buildInputs", inputs (p.bash :: libs)),
    ("patches", sourcePaths files.cpythonPatches), ("separateDebugInfo", flag true),
    ("prePatch", .str "substituteInPlace configure --replace-fail '`/usr/bin/arch`' '\"i386\"'\n"),
    ("postPatch", .str (pkg!"substituteInPlace Lib/subprocess.py \\\n  --replace-fail \"'/bin/sh'\" \"'{p.bash}/bin/sh'\"\n")),
    ("preConfigure", .str (include_str "pre-configure.sh")),
    ("configureFlags", .array (flags.map TemplateAttr.str)), ("setupHook", .str setup),
    ("postInstall", .str install), ("preFixup", .str ""), ("postFixup", .str "")]
    (env := env ++ mainProgram executable)
    (outChecks := [("disallowedReferences", .array [.str (p.openssl.ref "dev")])])

end
end Nixpkgs.Darwin.Python
